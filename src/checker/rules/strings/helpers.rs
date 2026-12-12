use std::{cmp, time::Duration};

use carcara_macros::match_term;

use crate::{
    ast::{BindingList, Constant, Operator, Rc, Term, build_term, polyeq, pool::Pool},
    checker::{
        error::CheckerError,
        rules::{RuleResult, assert_eq, assert_polyeq_expected},
    },
};

/// Direction enum to simplify the implementation for all rules that were split
/// into `_prefix` and `_suffix` versions
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Direction {
    Prefix,
    Suffix,
}

impl Direction {
    pub fn from_rev(rev: bool) -> Self {
        if rev {
            Direction::Suffix
        } else {
            Direction::Prefix
        }
    }
}

/// A function that takes an `Rc<Term>` and returns a vector corresponding to
/// the flat form of that term.
///
/// In this flat form, all `str.++` applications are dissolved and every
/// argument of those applications is inserted into the vector (e.g., `(str.++
/// a (str.++ b c))` would lead to `[a, b, c]`, where `a`, `b` and `c` are
/// arbitrary String terms). Furthermore, all String constants are broken
/// into constants of size one and are inserted into the vector too.
///
/// All String terms that aren't `str.++` applications can be seen as `(str.++ term "")`.
/// So, applying `flatten` to them would lead to `[term]`. Furthermore,
/// the empty String isn't mapped to any entry in the vector, so `flatten`
/// applied to `""` leads to an empty vector.
pub fn string_concat_flatten(pool: &mut Pool, term: &Rc<Term>) -> Vec<Rc<Term>> {
    let mut flattened = Vec::new();
    if let Term::Const(Constant::String(s)) = term.as_ref() {
        flattened.extend(
            s.chars()
                .map(|c| pool.add(Term::Const(Constant::String(c.to_string())))),
        );
    } else if let Some(args) = match_term!((strconcat ...) = term) {
        for arg in args {
            flattened.extend(string_concat_flatten(pool, arg));
        }
    } else {
        flattened.push(term.clone());
    }
    flattened
}

/// Flattens a string term using [`string_concat_flatten`] and returns an error
/// if the resulting flat form is empty.
pub fn flatten_non_empty(pool: &mut Pool, term: &Rc<Term>) -> Result<Vec<Rc<Term>>, CheckerError> {
    let flat = string_concat_flatten(pool, term);
    if flat.is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", term.clone()));
    }
    Ok(flat)
}

/// A function that takes an `Rc<Term>` and returns a vector corresponding to
/// the flat form of that term.
///
/// It works almost the same as `string_concat_flatten`, but it does not split string constants.
pub fn concat_extract(term: &Rc<Term>) -> Vec<Rc<Term>> {
    let mut flattened = Vec::new();
    if let Term::Const(Constant::String(s)) = term.as_ref() {
        if !s.is_empty() {
            flattened.push(term.clone());
        }
    } else if let Some(args) = match_term!((strconcat ...) = term) {
        for arg in args {
            flattened.extend(concat_extract(arg));
        }
    } else {
        flattened.push(term.clone());
    }
    flattened
}

pub fn is_compatible(s: &[Rc<Term>], t: &[Rc<Term>]) -> bool {
    match (s, t) {
        (_, []) => true,
        ([], _) => true,
        ([h1, t1 @ ..], [h2, t2 @ ..]) => {
            if h1 == h2 {
                is_compatible(t1, t2)
            } else {
                false
            }
        }
    }
}

pub fn overlap(s: &[Rc<Term>], t: &[Rc<Term>]) -> usize {
    match s {
        [] => 0,
        [_, tail @ ..] => {
            if is_compatible(s, t) {
                0
            } else {
                1 + overlap(tail, t)
            }
        }
    }
}

/// A function to standardize String constants and `str.++` applications
/// across a term.
///
/// It takes an `Rc<Term>` and returns an equivalent `Rc<Term>` where all String
/// constants of size greater than one are broken into `str.++` applications
/// of their characters (`"abc"` would become `(str.++ "a" "b" "c")`), and
/// nested `str.++` applications are dissolved, remaining just one application
/// with all the previous nested arguments (e.g., `(str.++ a (str.++ b (str.++ c "")))` would lead to `(str.++ a b c)`).
pub fn expand_string_constants(pool: &mut Pool, term: &Rc<Term>) -> Rc<Term> {
    match term.as_ref() {
        Term::Const(Constant::String(s)) => {
            let args: Vec<Rc<Term>> = s
                .chars()
                .map(|c| pool.add(Term::Const(Constant::String(c.to_string()))))
                .collect();
            concat(pool, args)
        }
        Term::Op(op, args) => match op {
            Operator::StrConcat => {
                let mut new_args = Vec::new();
                // (str.++ "a" (str.++ "b" "c")) => (str.++ "a" "b" "c")
                for arg in args {
                    let expanded_arg = expand_string_constants(pool, arg);
                    match expanded_arg.as_ref() {
                        Term::Const(Constant::String(s)) if s.is_empty() => {}
                        Term::Op(Operator::StrConcat, inner_args) => {
                            new_args.extend(inner_args.iter().cloned());
                        }
                        _ => new_args.push(expanded_arg),
                    }
                }
                concat(pool, new_args)
            }
            _ => {
                let new_args = args
                    .iter()
                    .map(|a| expand_string_constants(pool, a))
                    .collect();
                pool.add(Term::Op(*op, new_args))
            }
        },
        Term::App(func, args) => {
            let new_args = args
                .iter()
                .map(|term| expand_string_constants(pool, term))
                .collect();
            pool.add(Term::App(func.clone(), new_args))
        }
        Term::Let(bindings, inner) => {
            let new_bindings = BindingList(
                bindings
                    .0
                    .iter()
                    .map(|(var, val)| (var.clone(), expand_string_constants(pool, val)))
                    .collect(),
            );
            let new_inner = expand_string_constants(pool, inner);
            pool.add(Term::Let(new_bindings, new_inner))
        }
        Term::Binder(q, bindings, inner) => {
            let new_inner = expand_string_constants(pool, inner);
            pool.add(Term::Binder(*q, bindings.clone(), new_inner))
        }
        Term::ParamOp { op, op_args, args } => {
            let new_args = args
                .iter()
                .map(|term| expand_string_constants(pool, term))
                .collect();
            pool.add(Term::ParamOp {
                op: *op,
                op_args: op_args.clone(),
                args: new_args,
            })
        }
        Term::AsOp(op, sort, args) => {
            let new_args = args
                .iter()
                .map(|term| expand_string_constants(pool, term))
                .collect();
            pool.add(Term::AsOp(*op, sort.clone(), new_args))
        }
        Term::Match(t, cases) => {
            let new_t = expand_string_constants(pool, t);
            let new_cases = cases
                .iter()
                .map(|case| crate::ast::MatchCase {
                    pattern: case.pattern.clone(),
                    body: expand_string_constants(pool, &case.body),
                })
                .collect();
            pool.add(Term::Match(new_t, new_cases))
        }
        Term::Var(..) | Term::Const(_) => term.clone(),
    }
}

/// Expands string constants and flattens `str.++` applications in both `got`
/// and `expected`, and asserts that the resulting terms are equal.
pub fn assert_expanded_eq(pool: &mut Pool, got: &Rc<Term>, expected: &Rc<Term>) -> RuleResult {
    let got = expand_string_constants(pool, got);
    let expected = expand_string_constants(pool, expected);
    assert_eq(&got, &expected)
}

/// A function to reconstruct a term given its flat form.
///
/// It takes a vector of `Rc<Term>` and returns a new term based on the length
/// of the flat form vector. If the vector is empty, it's equivalent to the
/// empty String. If the length is equal to one, the only term of the vector
/// is returned. Finally, if the length is greater than one, an `str.++`
/// application is returned with the flat form vector as its arguments (e.g.,
/// `[a, "b", c]` would lead to `(str.++ a "b" c)`, where `a` and `c` are
/// arbitrary terms).
pub fn concat(pool: &mut Pool, terms: Vec<Rc<Term>>) -> Rc<Term> {
    match terms.len() {
        0 => pool.add(Term::new_string("")),
        1 => terms[0].clone(),
        _ => pool.add(Term::Op(Operator::StrConcat, terms)),
    }
}

/// A function to check if a term is a prefix or suffix of another.
///
/// It takes two `Rc<Term>` and a [`Direction`]. If `direction` is
/// [`Direction::Prefix`], it checks if the second term is a prefix of the first
/// one, and if it's [`Direction::Suffix`], it checks if it's a suffix.
///
/// The function throws an error if the prefix/suffix is larger than the main
/// term. It returns the prefix/suffix in flat form if the check was successful.
pub fn is_prefix_or_suffix(
    pool: &mut Pool,
    term: &Rc<Term>,
    pref: &Rc<Term>,
    direction: Direction,
    polyeq_time: &mut Duration,
) -> Result<Vec<Rc<Term>>, CheckerError> {
    let mut t_flat = string_concat_flatten(pool, term);
    let mut p_flat = string_concat_flatten(pool, pref);
    if direction == Direction::Suffix {
        t_flat.reverse();
        p_flat.reverse();
    }
    if p_flat.len() > t_flat.len() {
        if direction == Direction::Suffix {
            return Err(CheckerError::ExpectedToBeSuffix(pref.clone(), term.clone()));
        } else {
            return Err(CheckerError::ExpectedToBePrefix(pref.clone(), term.clone()));
        }
    }
    for (i, el) in p_flat.iter().enumerate() {
        assert_polyeq_expected(el, t_flat[i].clone(), polyeq_time)?;
    }
    if direction == Direction::Suffix {
        p_flat.reverse();
    }
    Ok(p_flat)
}

pub type Suffixes = (Vec<Rc<Term>>, Vec<Rc<Term>>);

/// A function to remove the longest common prefix or suffix.
///
/// It takes two `Rc<Term>` and a [`Direction`]. If `direction` is
/// [`Direction::Prefix`], it removes the longest common prefix, and if it's
/// [`Direction::Suffix`], the longest common suffix.
///
/// It returns two vectors with the remaining terms after the removal in flat
/// form (e.g., the remaining suffixes after a prefix removal or vice versa).
///
/// If the terms don't share common prefixes or suffixes, the function
/// doesn't remove anything, so the tuple returned is the flat form for both of
/// them.
pub fn strip_prefix_or_suffix(
    pool: &mut Pool,
    s: &Rc<Term>,
    t: &Rc<Term>,
    direction: Direction,
    polyeq_time: &mut Duration,
) -> Suffixes {
    let mut s_flat = string_concat_flatten(pool, s);
    let mut t_flat = string_concat_flatten(pool, t);
    if direction == Direction::Suffix {
        s_flat.reverse();
        t_flat.reverse();
    }
    let mut prefix = 0;
    while (prefix < cmp::min(s_flat.len(), t_flat.len()))
        && polyeq(&s_flat[prefix], &t_flat[prefix], polyeq_time)
    {
        prefix += 1;
    }
    let mut s_suffix = s_flat.get(prefix..).unwrap_or_default().to_vec();
    let mut t_suffix = t_flat.get(prefix..).unwrap_or_default().to_vec();
    if direction == Direction::Suffix {
        s_suffix.reverse();
        t_suffix.reverse();
    }
    (s_suffix, t_suffix)
}

/// A function to check if a String has a length equal to one.
///
/// It takes an `Rc<Term>` and throws an error if the term isn't a String
/// constant (we can't compute lengths properly in this case) or isn't a String
/// constant of size one.
pub fn string_check_length_one(term: &Rc<Term>) -> Result<(), CheckerError> {
    if let Term::Const(Constant::String(s)) = term.as_ref()
        && s.chars().count() == 1
    {
        return Ok(());
    }
    Err(CheckerError::ExpectedStringConstantOfLengthOne(
        term.clone(),
    ))
}

pub fn build_skolem_prefix(pool: &mut Pool, u: &Rc<Term>, n: &Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} 0 {n.clone()}))
}

pub fn build_skolem_suffix_rem(pool: &mut Pool, u: &Rc<Term>, n: &Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} {n.clone()} (- (strlen {u.clone()}) {n.clone()})))
}

pub fn build_skolem_suffix(pool: &mut Pool, u: &Rc<Term>, n: &Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} (- (strlen {u.clone()}) {n.clone()}) {n.clone()}))
}

pub fn build_skolem_unify_split(
    pool: &mut Pool,
    t: &Rc<Term>,
    s: &Rc<Term>,
    direction: Direction,
) -> Rc<Term> {
    let t_len = pool.add(Term::Op(Operator::StrLen, vec![t.clone()]));
    let s_len = pool.add(Term::Op(Operator::StrLen, vec![s.clone()]));
    let (true_branch, false_branch) = match direction {
        Direction::Prefix => (
            build_skolem_suffix_rem(pool, t, &s_len),
            build_skolem_suffix_rem(pool, s, &t_len),
        ),
        Direction::Suffix => {
            let n_t = build_term!(pool, (- {t_len.clone()} {s_len.clone()}));
            let n_s = build_term!(pool, (- {s_len.clone()} {t_len.clone()}));
            (
                build_skolem_prefix(pool, t, &n_t),
                build_skolem_prefix(pool, s, &n_s),
            )
        }
    };
    build_term!(pool, (ite (>= {t_len} {s_len}) {true_branch} {false_branch}))
}

/// A function that takes a list of regular expressions and returns the term corresponding to the
/// application of the concatenation operator to them.
///
/// If the list contains only one regular expression, it returns it directly.
pub fn singleton_elim(pool: &mut Pool, r_list: Vec<Rc<Term>>) -> Rc<Term> {
    match r_list.len() {
        1 => r_list[0].clone(),
        _ => pool.add(Term::Op(Operator::ReConcat, r_list)),
    }
}

/// A function to calculate the fixed length of a regular expression `r` (size of strings that
/// match that RE) if it can be inferred.
///
/// It takes an `Rc<Term>` and recursively match over the regular expression operators whose length
/// can be inferred. It throws an error if the term length cannot be evaluated, i.e., if the length
/// of the term itself or one of its arguments cannot be inferred.
pub fn str_fixed_len_re(r: &Rc<Term>) -> Result<usize, CheckerError> {
    fn has_same_length(
        args: &[Rc<Term>],
        r: &Rc<Term>,
        ignore: Operator,
    ) -> Result<usize, CheckerError> {
        let should_ignore = |term: &Term| term.as_op().is_some_and(|(op, _)| op == ignore);
        let mut iter = args
            .iter()
            .filter(|a| !should_ignore(a))
            .map(str_fixed_len_re);
        let Some(first) = iter.next() else {
            return Err(CheckerError::LengthCannotBeEvaluated(r.clone()));
        };
        let first = first?;
        for size in iter {
            let size = size?;
            if size != first {
                return Err(CheckerError::LengthCannotBeEvaluated(r.clone()));
            }
        }
        Ok(first)
    }

    match r.as_ref() {
        Term::Op(Operator::ReConcat, args) => {
            let mut lengths = args.iter().map(str_fixed_len_re);
            lengths.try_fold(0, |acc, x| Ok(acc + x?))
        }
        Term::Op(Operator::ReAllChar, _) => Ok(1),
        Term::Op(Operator::ReRange, _) => Ok(1),
        Term::Op(Operator::StrToRe, args) => {
            let [s_1] = args.as_slice() else {
                return Err(CheckerError::LengthCannotBeEvaluated(r.clone()));
            };
            match s_1.as_ref() {
                Term::Const(Constant::String(s)) => Ok(s.chars().count()),
                _ => Err(CheckerError::LengthCannotBeEvaluated(r.clone())),
            }
        }
        Term::Op(Operator::ReUnion, args) => has_same_length(args, r, Operator::ReNone),
        Term::Op(Operator::ReIntersection, args) => has_same_length(args, r, Operator::ReAll),
        _ => Err(CheckerError::LengthCannotBeEvaluated(r.clone())),
    }
}
