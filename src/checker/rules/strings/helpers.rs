use std::{cmp, time::Duration};

use carcara_macros::match_term;

use crate::{
    ast::{Constant, Operator, Rc, Term, build_term, polyeq, pool::Pool},
    checker::{error::CheckerError, rules::assert_polyeq_expected},
};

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
pub fn string_concat_flatten(pool: &mut Pool, term: Rc<Term>) -> Vec<Rc<Term>> {
    let mut flattened = Vec::new();
    if let Term::Const(Constant::String(s)) = term.as_ref() {
        flattened.extend(
            s.chars()
                .map(|c| pool.add(Term::Const(Constant::String(c.to_string())))),
        );
    } else if let Some(args) = match_term!((strconcat ...) = term) {
        for arg in args {
            flattened.extend(string_concat_flatten(pool, arg.clone()));
        }
    } else {
        flattened.push(term.clone());
    }
    flattened
}

/// A function that takes an `Rc<Term>` and returns a vector corresponding to
/// the flat form of that term.
///
/// It works almost the same as `string_concat_flatten`, but it does not split string constants.
pub fn concat_extract(term: Rc<Term>) -> Vec<Rc<Term>> {
    let mut flattened = Vec::new();
    if let Term::Const(Constant::String(s)) = term.as_ref() {
        if !s.is_empty() {
            flattened.push(term.clone());
        }
    } else if let Some(args) = match_term!((strconcat ...) = term) {
        for arg in args {
            flattened.extend(concat_extract(arg.clone()));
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
        [] | [_] => 0,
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
            match args.len() {
                0 => pool.add(Term::new_string("")),
                1 => args[0].clone(),
                _ => pool.add(Term::Op(Operator::StrConcat, args)),
            }
        }
        Term::Op(op, args) => match op {
            Operator::StrConcat => {
                let mut new_args = Vec::new();
                // (str.++ "a" (str.++ "b" "c")) => (str.++ "a" "b" "c")
                for arg in args {
                    new_args.extend(string_concat_flatten(pool, arg.clone()));
                }
                pool.add(Term::Op(*op, new_args))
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
        Term::Let(binding, inner) => {
            let new_inner = expand_string_constants(pool, inner);
            pool.add(Term::Let(binding.clone(), new_inner))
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
/// It takes two `Rc<Term>` and a reverse parameter. If the reverse parameter is
/// set to `false`, it checks if the second term is a prefix of the first one,
/// and if it's set to `true`, it checks if it's a suffix.
///
/// The function throws an error if the prefix/suffix is larger than the main
/// term. It returns the prefix/suffix in flat form if the check was successful.
pub fn is_prefix_or_suffix(
    pool: &mut Pool,
    term: Rc<Term>,
    pref: Rc<Term>,
    rev: bool,
    polyeq_time: &mut Duration,
) -> Result<Vec<Rc<Term>>, CheckerError> {
    let mut t_flat = string_concat_flatten(pool, term.clone());
    let mut p_flat = string_concat_flatten(pool, pref.clone());
    if rev {
        t_flat.reverse();
        p_flat.reverse();
    }
    if p_flat.len() > t_flat.len() {
        if rev {
            return Err(CheckerError::ExpectedToBeSuffix(pref, term));
        } else {
            return Err(CheckerError::ExpectedToBePrefix(pref, term));
        }
    }
    for (i, el) in p_flat.iter().enumerate() {
        assert_polyeq_expected(el, t_flat[i].clone(), polyeq_time)?;
    }
    if rev {
        p_flat.reverse();
    }
    Ok(p_flat)
}

/// An application of `is_prefix_or_suffix` where the reverse parameter is set
/// to `false` by default.
pub fn is_prefix(
    pool: &mut Pool,
    term: Rc<Term>,
    pref: Rc<Term>,
    polyeq_time: &mut Duration,
) -> Result<Vec<Rc<Term>>, CheckerError> {
    is_prefix_or_suffix(pool, term, pref, false, polyeq_time)
}

/// An application of `is_prefix_or_suffix` where the reverse parameter is set
/// to `true` by default.
pub fn is_suffix(
    pool: &mut Pool,
    term: Rc<Term>,
    pref: Rc<Term>,
    polyeq_time: &mut Duration,
) -> Result<Vec<Rc<Term>>, CheckerError> {
    is_prefix_or_suffix(pool, term, pref, true, polyeq_time)
}

pub type Suffixes = (Vec<Rc<Term>>, Vec<Rc<Term>>);

/// A function to remove the longest common prefix or suffix.
///
/// It takes two `Rc<Term>` and a reverse parameter. If the parameter is set to
/// `false`, it removes the longest common prefix, and if it's set to `true`,
/// the longest common suffix.
///
/// The function throws an error if the terms aren't `str.++` applications.
/// It returns two vectors with the remaining terms after the removal in flat
/// form (e.g., the remaining suffixes after a prefix removal or vice versa).
///
/// If the terms don't share common prefixes or suffixes, the function
/// doesn't remove anything, so the tuple returned is the flat form for both of
/// them.
pub fn strip_prefix_or_suffix(
    pool: &mut Pool,
    s: Rc<Term>,
    t: Rc<Term>,
    rev: bool,
    polyeq_time: &mut Duration,
) -> Result<Suffixes, CheckerError> {
    let mut s_flat = string_concat_flatten(pool, s.clone());
    let mut t_flat = string_concat_flatten(pool, t.clone());
    if rev {
        s_flat.reverse();
        t_flat.reverse();
    }
    if s_flat.is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s));
    }
    if t_flat.is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t));
    }
    let mut prefix = 0;
    while (prefix < cmp::min(s_flat.len(), t_flat.len()))
        && polyeq(&s_flat[prefix], &t_flat[prefix], polyeq_time)
    {
        prefix += 1;
    }
    let mut s_suffix = s_flat.get(prefix..).unwrap_or_default().to_vec();
    let mut t_suffix = t_flat.get(prefix..).unwrap_or_default().to_vec();
    if rev {
        s_suffix.reverse();
        t_suffix.reverse();
    }
    Ok((s_suffix, t_suffix))
}

/// A function to check if a String has a length equal to one.
///
/// It takes an `Rc<Term>` and throws an error if the term isn't a String
/// constant (we can't compute lengths properly in this case) or isn't a String
/// constant of size one.
pub fn string_check_length_one(term: Rc<Term>) -> Result<(), CheckerError> {
    if let Term::Const(Constant::String(s)) = term.as_ref()
        && s.len() == 1
    {
        return Ok(());
    }
    Err(CheckerError::ExpectedStringConstantOfLengthOne(term))
}

pub fn build_skolem_prefix(pool: &mut Pool, u: Rc<Term>, n: Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} 0 {n.clone()}))
}

pub fn build_skolem_suffix_rem(pool: &mut Pool, u: Rc<Term>, n: Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} {n.clone()} (- (strlen {u.clone()}) {n})))
}

pub fn build_skolem_suffix(pool: &mut Pool, u: Rc<Term>, n: Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {u.clone()} (- (strlen {u.clone()}) {n.clone()}) {n.clone()}))
}

pub fn build_skolem_unify_split_prefix(pool: &mut Pool, t: Rc<Term>, s: Rc<Term>) -> Rc<Term> {
    let t_len = pool.add(Term::Op(Operator::StrLen, vec![t.clone()]));
    let s_len = pool.add(Term::Op(Operator::StrLen, vec![s.clone()]));
    let true_branch = build_skolem_suffix_rem(pool, t.clone(), s_len).clone();
    let false_branch = build_skolem_suffix_rem(pool, s.clone(), t_len).clone();
    build_term!(pool, (ite (>= (strlen {t.clone()}) (strlen {s.clone()})) {true_branch} {false_branch}))
}

pub fn build_skolem_unify_split_suffix(pool: &mut Pool, t: Rc<Term>, s: Rc<Term>) -> Rc<Term> {
    let t_len = pool.add(Term::Op(Operator::StrLen, vec![t.clone()]));
    let s_len = pool.add(Term::Op(Operator::StrLen, vec![s.clone()]));
    let n_t = build_term!(pool, (- {t_len.clone()} {s_len.clone()}));
    let n_s = build_term!(pool, (- {s_len.clone()} {t_len.clone()}));
    let true_branch = build_skolem_prefix(pool, t.clone(), n_t).clone();
    let false_branch = build_skolem_prefix(pool, s.clone(), n_s).clone();
    build_term!(pool, (ite (>= (strlen {t.clone()}) (strlen {s.clone()})) {true_branch} {false_branch}))
}

pub fn build_str_suffix_len(pool: &mut Pool, s: Rc<Term>, n: Rc<Term>) -> Rc<Term> {
    build_term!(pool, (strsubstr {s.clone()} (- (strlen {s.clone()}) {n.clone()}) {n.clone()}))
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
pub fn str_fixed_len_re(pool: &mut Pool, r: Rc<Term>) -> Result<usize, CheckerError> {
    fn has_same_length(
        pool: &mut Pool,
        args: &[Rc<Term>],
        r: Rc<Term>,
        ignore: Operator,
    ) -> Result<usize, CheckerError> {
        let should_ignore = |term: &Term| term.as_op().is_some_and(|(op, _)| op == ignore);
        let mut iter = args
            .iter()
            .filter(|a| !should_ignore(a))
            .map(|a| str_fixed_len_re(pool, a.clone()));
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
            let mut lengths = args.iter().map(|a| str_fixed_len_re(pool, a.clone()));
            lengths.try_fold(0, |acc, x| Ok(acc + x?))
        }
        Term::Op(Operator::ReAllChar, _) => Ok(1),
        Term::Op(Operator::ReRange, _) => Ok(1),
        Term::Op(Operator::StrToRe, args) => {
            let s_1 = args.first().unwrap();
            match s_1.as_ref() {
                Term::Const(Constant::String(s)) => Ok(s.len()),
                _ => Err(CheckerError::LengthCannotBeEvaluated(r.clone())),
            }
        }
        Term::Op(Operator::ReUnion, args) => {
            has_same_length(pool, args, r.clone(), Operator::ReNone)
        }
        Term::Op(Operator::ReIntersection, args) => {
            has_same_length(pool, args, r.clone(), Operator::ReAll)
        }
        _ => Err(CheckerError::LengthCannotBeEvaluated(r.clone())),
    }
}
