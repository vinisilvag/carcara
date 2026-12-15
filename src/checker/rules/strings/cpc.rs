use super::super::{
    RuleArgs, RuleResult, assert_clause_len, assert_eq, assert_num_args, assert_num_premises,
    assert_operation_len, get_premise_term,
};
use crate::{
    ast::{
        Binder, BindingList, Constant, Operator, Rc, Sort, Term, build_term, match_term_err,
        pool::Pool,
    },
    checker::{
        error::{CheckerError, StringError, err},
        rules::{
            assert_polyeq,
            strings::helpers::{
                Direction, assert_expanded_eq, build_skolem_prefix, build_skolem_suffix,
                build_skolem_suffix_rem, build_skolem_unify_split, concat, concat_extract,
                expand_string_constants, flatten_non_empty, is_prefix_or_suffix, overlap,
                singleton_elim, str_fixed_len_re, string_check_length_one, string_concat_flatten,
                strip_prefix_or_suffix,
            },
        },
    },
};

/// Helper function for implementing the `re_kleene_unfold_pos` and `re_concat_unfold_pos` rules.
///
/// Internally handles the generation of the Skolem term resulting from `re_unfold_pos_component`,
/// as well as the recursive step `re_unfold_pos_concat_recursive` to produce the resulting term.
fn re_unfold_pos_concat(
    pool: &mut Pool,
    t: Rc<Term>,
    r: Rc<Term>,
) -> Result<(Rc<Term>, Rc<Term>), CheckerError> {
    /// Generates a Skolem term used for the positive unfolding in the general case.
    ///
    /// The generated Skolem has the following structure:
    /// ```text
    /// ε x. ∃ k_0, ..., k_n, R_0, ..., R_n.
    ///   (and (= t (str.++ k_0 k_1 ... k_i-1 x k_i+1 ... k_n))
    ///        (str.in_re k_0 R_0)
    ///        (str.in_re k_1 R_1)
    ///        ...
    ///        (str.in_re x R_i)
    ///        ...
    ///        (str.in_re k_n R_n))
    /// ```
    ///
    /// where `t` is the target string reconstructed by concatenating all `k_i`, and `i` is the
    /// index of the current string k being processed in the concatenation.
    fn re_unfold_pos_component(
        pool: &mut Pool,
        t: Rc<Term>,
        i: usize,
        previous_ks: &mut Vec<Rc<Term>>,
        previous_rs: &mut Vec<Rc<Term>>,
    ) -> Rc<Term> {
        let str_sort = pool.add_sort(Sort::String);
        let reglan_sort = pool.add_sort(Sort::RegLan);
        let x = pool.add(Term::new_var("x", str_sort.clone()));

        let mut and_args: Vec<Rc<Term>> = Vec::new();
        let mut concat_args: Vec<Rc<Term>> = Vec::new();
        let mut exists_binding_list: Vec<(String, Rc<Sort>)> = Vec::new();

        for j in 0..i {
            let k_j = pool.add(Term::new_var(format!("k_{j}"), str_sort.clone()));
            let r_j = pool.add(Term::new_var(format!("R_{j}"), reglan_sort.clone()));
            concat_args.push(k_j.clone());
            and_args.push(build_term!(pool, (strinre {k_j.clone()} {r_j.clone()})));
            exists_binding_list.push((format!("k_{j}"), str_sort.clone()));
            exists_binding_list.push((format!("R_{j}"), reglan_sort.clone()));
        }

        concat_args.push(x.clone());
        concat_args.extend(previous_ks.clone());
        let ks_concat = pool.add(Term::Op(Operator::StrConcat, concat_args));

        let r_i = pool.add(Term::new_var(format!("R_{i}"), reglan_sort.clone()));
        exists_binding_list.push((format!("R_{i}"), reglan_sort.clone()));
        and_args.push(build_term!(pool, (strinre {x.clone()} {r_i.clone()})));
        for (j, _) in previous_rs.iter().enumerate() {
            and_args.push(
                build_term!(pool, (strinre {previous_ks[j].clone()} {previous_rs[j].clone()})),
            );
            let sum = i + j + 1;
            exists_binding_list.push((format!("R_{sum}"), reglan_sort.clone()));
        }

        let equality = build_term!(pool, (= {t.clone()} {ks_concat.clone()}));
        and_args.insert(0, equality);

        let conjunction = pool.add(Term::Op(Operator::And, and_args));
        let exists_binder = pool.add(Term::Binder(
            Binder::Exists,
            BindingList(exists_binding_list),
            conjunction,
        ));
        let choice_binder = pool.add(Term::Binder(
            Binder::Choice,
            BindingList(vec![("x".into(), str_sort.clone())]),
            exists_binder,
        ));

        previous_ks.insert(0, choice_binder.clone());
        previous_rs.insert(0, r_i.clone());

        choice_binder
    }

    fn re_unfold_pos_concat_recursive(
        pool: &mut Pool,
        t: Rc<Term>,
        r: Rc<Term>,
        previous_ks: &mut Vec<Rc<Term>>,
        previous_rs: &mut Vec<Rc<Term>>,
        n: usize,
    ) -> Result<(Rc<Term>, Rc<Term>), CheckerError> {
        match r.as_ref() {
            Term::Op(Operator::ReConcat, args) => {
                if let [r_1, r_2 @ ..] = &args[..] {
                    let re_conc = pool.add(Term::Op(Operator::ReConcat, r_2.to_vec()));
                    let (c, m) = re_unfold_pos_concat_recursive(
                        pool,
                        t.clone(),
                        re_conc,
                        previous_ks,
                        previous_rs,
                        n + 1,
                    )?;
                    match r_1.as_ref() {
                        Term::Op(Operator::StrToRe, str_to_re_args) => {
                            let s = str_to_re_args.first().unwrap();
                            Ok((build_term!(pool, (strconcat {s.clone()} {c.clone()})), m))
                        }
                        _ => {
                            let k = re_unfold_pos_component(pool, t, n, previous_ks, previous_rs);
                            Ok((
                                build_term!(pool, (strconcat {k.clone()} {c.clone()})),
                                build_term!(
                                    pool,
                                    (and (strinre {k.clone()} {r_1.clone()}) {m.clone()})
                                ),
                            ))
                        }
                    }
                } else {
                    Ok((
                        pool.add(Term::new_string("")),
                        pool.add(Term::new_bool(true)),
                    ))
                }
            }
            _ => err!("cannot apply the re_unfold_pos rule to the regular expression term '{r}'"),
        }
    }

    re_unfold_pos_concat_recursive(
        pool,
        t.clone(),
        r.clone(),
        &mut Vec::new(),
        &mut Vec::new(),
        0,
    )
}

pub fn concat_eq(
    RuleArgs {
        premises,
        args,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_num_args(args, 1)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= x y) = &conclusion[0])?;

    let term = get_premise_term(&premises[0])?;
    let rev = args[0].as_bool_err()?;
    let (s, t) = match_term_err!((= s t) = term)?;

    let (ss, ts) = strip_prefix_or_suffix(pool, s, t, Direction::from_rev(rev), polyeq_time);
    let ss_concat = concat(pool, ss);
    let ts_concat = concat(pool, ts);
    let expected = build_term!(
        pool,
        (= {ss_concat} {ts_concat})
    );

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

pub fn concat_unify(
    RuleArgs {
        premises,
        args,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_num_args(args, 1)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= x y) = &conclusion[0])?;

    let term = get_premise_term(&premises[0])?;
    let prefixes = get_premise_term(&premises[1])?;
    let rev = args[0].as_bool_err()?;
    let (s, t) = match_term_err!((= s t) = term)?;
    let (s_1, t_1) = match_term_err!((= (strlen s_1) (strlen t_1)) = prefixes)?;

    let s_1 = is_prefix_or_suffix(pool, s, s_1, Direction::from_rev(rev), polyeq_time)?;
    let t_1 = is_prefix_or_suffix(pool, t, t_1, Direction::from_rev(rev), polyeq_time)?;
    let s_concat = concat(pool, s_1);
    let t_concat = concat(pool, t_1);
    let expected = build_term!(
        pool,
        (= {s_concat} {t_concat})
    );

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

fn concat_csplit(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
    direction: Direction,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_1 x) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_len = match_term_err!((not (= (strlen t_len) 0)) = length)?;

    flatten_non_empty(pool, t)?;
    let s_flat = flatten_non_empty(pool, s)?;

    is_prefix_or_suffix(pool, t, t_len, direction, polyeq_time)?;
    let right_eq = match direction {
        Direction::Prefix => {
            let c = &s_flat[0];
            string_check_length_one(c)?;
            let n = pool.add(Term::new_int(1));
            vec![c.clone(), build_skolem_suffix_rem(pool, t_len, &n)]
        }
        Direction::Suffix => {
            let c = s_flat.last().unwrap();
            string_check_length_one(c)?;
            let n = build_term!(pool, (- (strlen {t_len.clone()}) 1));
            vec![build_skolem_prefix(pool, t_len, &n), c.clone()]
        }
    };

    let right_eq_concat = concat(pool, right_eq);
    let expected = build_term!(
        pool,
        (= {t_len.clone()} {right_eq_concat})
    );

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

pub fn concat_csplit_prefix(args: RuleArgs) -> RuleResult {
    concat_csplit(args, Direction::Prefix)
}

pub fn concat_csplit_suffix(args: RuleArgs) -> RuleResult {
    concat_csplit(args, Direction::Suffix)
}

fn concat_split(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
    direction: Direction,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (and
            (or (= t_1 x) (= s_1 y))
            (not (= r ""))
            (> (strlen r) 0)
        ) = &conclusion[0]
    )?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let (t_len, s_len) = match_term_err!((not (= (strlen t_len) (strlen s_len))) = length)?;

    flatten_non_empty(pool, t)?;
    flatten_non_empty(pool, s)?;

    is_prefix_or_suffix(pool, t, t_len, direction, polyeq_time)?;
    is_prefix_or_suffix(pool, s, s_len, direction, polyeq_time)?;
    let t_len = expand_string_constants(pool, t_len);
    let s_len = expand_string_constants(pool, s_len);
    let r = build_skolem_unify_split(pool, &t_len, &s_len, direction);
    let or = match direction {
        Direction::Prefix => build_term!(
            pool,
            (or
                (=
                    {t_len.clone()}
                    (strconcat {s_len.clone()} {r.clone()})
                )
                (=
                    {s_len.clone()}
                    (strconcat {t_len.clone()} {r.clone()})
                )
            )
        ),
        Direction::Suffix => build_term!(
            pool,
            (or
                (=
                    {t_len.clone()}
                    (strconcat {r.clone()} {s_len.clone()})
                )
                (=
                    {s_len.clone()}
                    (strconcat {r.clone()} {t_len.clone()})
                )
            )
        ),
    };

    let empty = pool.add(Term::new_string(""));
    let expected = build_term!(
        pool,
        (and
            {or}
            (not (= {r.clone()} {empty}))
            (> (strlen {r}) 0)
        )
    );

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

pub fn concat_split_prefix(args: RuleArgs) -> RuleResult {
    concat_split(args, Direction::Prefix)
}

pub fn concat_split_suffix(args: RuleArgs) -> RuleResult {
    concat_split(args, Direction::Suffix)
}

fn concat_lprop(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
    direction: Direction,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (and
            (= t_len x)
            (not (= r ""))
            (> (strlen r) 0)
        ) = &conclusion[0]
    )?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let (t_len, s_len) = match_term_err!((> (strlen t_len) (strlen s_len)) = length)?;

    flatten_non_empty(pool, t)?;
    flatten_non_empty(pool, s)?;

    is_prefix_or_suffix(pool, t, t_len, direction, polyeq_time)?;
    is_prefix_or_suffix(pool, s, s_len, direction, polyeq_time)?;
    let t_len = expand_string_constants(pool, t_len);
    let s_len = expand_string_constants(pool, s_len);
    let r = build_skolem_unify_split(pool, &t_len, &s_len, direction);
    let c = match direction {
        Direction::Prefix => build_term!(pool, (strconcat {s_len} {r.clone()})),
        Direction::Suffix => build_term!(pool, (strconcat {r.clone()} {s_len})),
    };

    let empty = pool.add(Term::new_string(""));
    let expected = build_term!(
        pool,
        (and
            (= {t_len} {c})
            (not (= {r.clone()} {empty}))
            (> (strlen {r}) 0)
        )
    );

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

pub fn concat_lprop_prefix(args: RuleArgs) -> RuleResult {
    concat_lprop(args, Direction::Prefix)
}

pub fn concat_lprop_suffix(args: RuleArgs) -> RuleResult {
    concat_lprop(args, Direction::Suffix)
}

fn concat_cprop(
    RuleArgs { premises, conclusion, pool, .. }: RuleArgs,
    direction: Direction,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_conc (strconcat a b)) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_len = match_term_err!((not (= (strlen t_len) 0)) = length)?;

    let t_args = match_term_err!((strconcat ...) = t)?;
    let (t_component, w_1) = match (direction, t_args) {
        (Direction::Prefix, [t_1, w_1, ..]) => (t_1, w_1),
        (Direction::Suffix, [.., w_1, t_n]) => (t_n, w_1),
        _ => {
            return Err(CheckerError::TermOfWrongForm(
                "(str.++ t1 t2 ...)",
                t.clone(),
            ));
        }
    };
    assert_eq(t_component, t_len)?;

    let w_2 = match s.as_ref() {
        Term::Const(Constant::String(text)) => {
            if text.is_empty() {
                return Err(CheckerError::ExpectedToNotBeEmpty(s.clone()));
            }
            s
        }
        Term::Op(Operator::StrConcat, args) => match direction {
            Direction::Prefix => args.first(),
            Direction::Suffix => args.last(),
        }
        .ok_or_else(|| CheckerError::TermOfWrongForm("(str.++ s1 s2)", s.clone()))?,
        _ => return Err(CheckerError::TermOfWrongForm("(str.++ s1 s2)", s.clone())),
    };

    w_1.as_string_err()?;
    w_2.as_string_err()?;

    let mut w_2_flat = string_concat_flatten(pool, w_2);
    if w_2_flat.is_empty() {
        return Err(CheckerError::ExpectedToNotBeEmpty(w_2.clone()));
    }
    let mut w_1_flat = string_concat_flatten(pool, w_1);

    if direction == Direction::Suffix {
        w_2_flat.reverse();
        w_1_flat.reverse();
    }

    let v = 1 + overlap(&w_2_flat[1..], &w_1_flat);
    let v = pool.add(Term::new_int(v));

    let expected = match direction {
        Direction::Prefix => {
            let oc = build_skolem_prefix(pool, w_2, &v);
            let oc_len = build_term!(pool, (strlen {oc.clone()}));
            let r = build_skolem_suffix_rem(pool, t_len, &oc_len);
            build_term!(pool, (= {t_len.clone()} (strconcat {oc} {r})))
        }
        Direction::Suffix => {
            let oc = build_skolem_suffix(pool, w_2, &v);
            let rhs = build_term!(pool, (- (strlen {t_len.clone()}) (strlen {oc.clone()})));
            let r = build_skolem_prefix(pool, t_len, &rhs);
            build_term!(pool, (= {t_len.clone()} (strconcat {r} {oc})))
        }
    };

    assert_expanded_eq(pool, &conclusion[0], &expected)
}

pub fn concat_cprop_prefix(args: RuleArgs) -> RuleResult {
    concat_cprop(args, Direction::Prefix)
}

pub fn concat_cprop_suffix(args: RuleArgs) -> RuleResult {
    concat_cprop(args, Direction::Suffix)
}

pub fn string_decompose(
    RuleArgs {
        premises,
        args,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_num_args(args, 1)?;
    assert_clause_len(conclusion, 1)?;

    let nonneg = get_premise_term(&premises[0])?;
    let term = get_premise_term(&premises[1])?;
    let rev = args[0].as_bool_err()?;
    let (t, n) = match_term_err!((>= (strlen t) n) = term)?;
    assert_eq(match_term_err!((>= n 0) = nonneg)?, n)?;

    match_term_err!(
        (and
            (= t x)
            (= (strlen y) n)
        ) = &conclusion[0]
    )?;

    if rev {
        let split = build_term!(pool, (- (strlen {t.clone()}) {n.clone()}));
        let w_1 = build_skolem_prefix(pool, t, &split);
        let w_2_eunoia = build_skolem_suffix(pool, t, n);
        let expanded_eunoia = build_term!(
            pool,
            (and
                (= {t.clone()} (strconcat {w_1.clone()} {w_2_eunoia.clone()}))
                (= (strlen {w_2_eunoia}) {n.clone()})
            )
        );
        if assert_polyeq(&conclusion[0], &expanded_eunoia, polyeq_time).is_ok() {
            return Ok(());
        }
        let w_2 = build_skolem_suffix_rem(pool, t, &split);
        let expanded = build_term!(
            pool,
            (and
                (= {t.clone()} (strconcat {w_1} {w_2.clone()}))
                (= (strlen {w_2}) {n.clone()})
            )
        );
        assert_polyeq(&conclusion[0], &expanded, polyeq_time)
    } else {
        let w_1 = build_skolem_prefix(pool, t, n);
        let w_2 = build_skolem_suffix_rem(pool, t, n);
        let expanded = build_term!(
            pool,
            (and
                (= {t.clone()} (strconcat {w_1.clone()} {w_2}))
                (= (strlen {w_1}) {n.clone()})
            )
        );
        assert_polyeq(&conclusion[0], &expanded, polyeq_time)
    }
}

pub fn string_length_pos(RuleArgs { args, conclusion, polyeq_time, .. }: RuleArgs) -> RuleResult {
    assert_num_args(args, 1)?;
    assert_clause_len(conclusion, 1)?;

    let t = &args[0];
    // Note that the three occurrences of 't' are matched independently, since they
    // don't have to be identical to each other.
    let (t_1, t_2, t_3) = match_term_err!(
        (or
            (and
                (= (strlen t_1) 0)
                (= t_2 "")
            )
            (> (strlen t_3) 0)
        ) = &conclusion[0]
    )?;

    assert_polyeq(t_1, t, polyeq_time)?;
    assert_polyeq(t_2, t, polyeq_time)?;
    assert_polyeq(t_3, t, polyeq_time)?;

    Ok(())
}

pub fn string_length_non_empty(
    RuleArgs {
        premises, conclusion, polyeq_time, ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let term = get_premise_term(&premises[0])?;
    let t = match_term_err!((not (= t "")) = term)?;

    let t_conc = match_term_err!(
        (not
            (= (strlen t) 0)
        ) = &conclusion[0]
    )?;

    assert_polyeq(t_conc, t, polyeq_time)?;

    Ok(())
}

pub fn re_inter(RuleArgs { premises, conclusion, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2..)?;
    assert_clause_len(conclusion, 1)?;

    let (x_conc, rs) = match_term_err!((strinre x (reinter ...)) = &conclusion[0])?;

    assert_operation_len(Operator::ReIntersection, rs, premises.len())?;

    for (premise, r) in std::iter::zip(premises, rs) {
        let premise = get_premise_term(premise)?;
        let (x_premise, r_premise) = match_term_err!((strinre x_premise r_premise) = premise)?;
        assert_eq(x_premise, x_conc)?;
        assert_eq(r_premise, r)?;
    }

    Ok(())
}

pub fn re_concat(RuleArgs { premises, conclusion, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2..)?;
    assert_clause_len(conclusion, 1)?;

    let (ts_conc, rs_conc) =
        match_term_err!((strinre (strconcat ...) (reconcat ...)) = &conclusion[0])?;

    assert_operation_len(Operator::StrConcat, ts_conc, premises.len())?;
    assert_operation_len(Operator::ReConcat, rs_conc, premises.len())?;

    for ((premise, t), r) in premises.iter().zip(ts_conc).zip(rs_conc) {
        let premise = get_premise_term(premise)?;
        let (t_premise, r_premise) = match_term_err!((strinre t_premise r_premise) = premise)?;
        assert_eq(t, t_premise)?;
        assert_eq(r, r_premise)?;
    }

    Ok(())
}

pub fn re_kleene_star_unfold_pos(
    RuleArgs { premises, conclusion, pool, .. }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let term = get_premise_term(&premises[0])?;
    let (t, r) = match_term_err!((strinre t r) = term)?;

    match_term_err!((or (= t_1 "") (strinre t_2 t_3) (and t_4 (not (= t_5 "")) (not (= t_6 "")))) = &conclusion[0])?;

    let expanded = match r.as_ref() {
        Term::Op(Operator::ReKleeneClosure, args) => {
            if let Some(r_1) = args.first() {
                let new_t = pool.add(Term::Op(
                    Operator::ReConcat,
                    vec![r_1.clone(), r.clone(), r_1.clone()],
                ));
                let (k, m) = re_unfold_pos_concat(pool, t.clone(), new_t)?;
                let concat_args = concat_extract(&k);
                match &concat_args[..] {
                    [k_0, k_1, k_2] => {
                        let eq = build_term!(pool, (= {t.clone()} (strconcat {k_0.clone()} {k_1.clone()} {k_2.clone()})));
                        let empty = pool.add(Term::new_string(""));
                        let simplified = if m.is_bool_true() {
                            pool.add(Term::Op(Operator::And, vec![eq.clone()]))
                        } else {
                            match m.as_ref() {
                                Term::Op(Operator::And, args) => {
                                    let mut new_args: Vec<Rc<Term>> = Vec::new();
                                    new_args.push(eq.clone());
                                    new_args.extend(args.clone());
                                    pool.add(Term::Op(Operator::And, new_args))
                                }
                                _ => unreachable!(),
                            }
                        };
                        Ok(build_term!(
                            pool,
                            (or
                                (= {t.clone()} {empty.clone()})
                                (strinre {t.clone()} {r_1.clone()})
                                (and
                                    {simplified}
                                    (not (= {k_0.clone()} {empty.clone()}))
                                    (not (= {k_2.clone()} {empty}))
                                )
                            )
                        ))
                    }
                    _ => Err(CheckerError::TermOfWrongForm(
                        "(str.++ k1 k2 k3)",
                        k.clone(),
                    )),
                }
            } else {
                unreachable!()
            }
        }
        _ => Err(CheckerError::TermOfWrongForm("(re.* ...)", r.clone())),
    }?;

    assert_eq(&conclusion[0], &expanded)
}

pub fn re_concat_unfold_pos(RuleArgs { premises, conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let term = get_premise_term(&premises[0])?;
    let (t, r) = match_term_err!((strinre t r) = term)?;

    // Check conclusion possible formats
    let first_format = match_term_err!((= t_1 (strconcat ...)) = &conclusion[0]);
    let second_format = match_term_err!((and (= t_1 (strconcat ...)) (and ...)) = &conclusion[0]);
    if first_format.is_err() && second_format.is_err() {
        return Err(CheckerError::TermOfWrongForm(
            "(= t_1 (str.++ ...)) or (and (= t_1 (str.++ ...)) (and ...))",
            conclusion[0].clone(),
        ));
    }

    let expanded = match r.as_ref() {
        Term::Op(Operator::ReConcat, _) => {
            let (tk, m) = re_unfold_pos_concat(pool, t.clone(), r.clone())?;
            let concat_args = concat_extract(&tk);
            let new_concat = pool.add(Term::Op(Operator::StrConcat, concat_args));
            let teq = build_term!(pool, (= {t.clone()} {new_concat.clone()}));
            if m.is_bool_true() {
                Ok(teq)
            } else {
                Ok(build_term!(pool, (and {teq.clone()} {m.clone()})))
            }
        }
        _ => Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone())),
    }?;

    assert_eq(&conclusion[0], &expanded)
}

pub fn re_unfold_neg(RuleArgs { premises, conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    let term = get_premise_term(&premises[0])?;
    let (t, r) = match_term_err!((not (strinre t r)) = term)?;

    // The bound variable is named in the conclusion, and that name can't be free in `term`, since
    // the quantifier would capture it
    let quantifier = match conclusion[0].as_op() {
        Some((Operator::And, [_, q])) => q,
        _ => &conclusion[0],
    };
    let (_, bindings, _) = quantifier.as_binder_err()?;
    let [(l_name, _)] = bindings.as_slice() else {
        return err!("expected the quantifier to bind a single variable");
    };
    if pool
        .free_vars(term)
        .iter()
        .any(|v| v.as_var() == Some(l_name))
    {
        return err!("bound variable '{l_name}' captures a free variable of '{term}'");
    }

    let int_sort = pool.add_sort(Sort::Int);
    let l = pool.add(Term::new_var(l_name, int_sort.clone()));
    let pref = build_skolem_prefix(pool, t, &l);
    let suff = build_skolem_suffix_rem(pool, t, &l);

    let expanded = match r.as_ref() {
        Term::Op(Operator::ReKleeneClosure, args) => {
            match_term_err!(
                (and
                    (not (= t ""))
                    (forall ...
                        (or
                            (<= l 0)
                            (< (strlen t) l)
                            (not (strinre pref r_1))
                            (not (strinre suff r))
                        )
                    )
                ) = &conclusion[0]
            )?;

            if let Some(r_1) = args.first() {
                let inner = build_term!(pool,
                    (or
                        (<= {l.clone()} 0)
                        (< (strlen {t.clone()}) {l.clone()})
                        (not (strinre {pref.clone()} {r_1.clone()}))
                        (not (strinre {suff.clone()} {r.clone()}))
                    )
                );
                let quantifier = pool.add(Term::Binder(
                    Binder::Forall,
                    BindingList(vec![(l_name.clone(), int_sort.clone())]),
                    inner,
                ));
                let empty = pool.add(Term::new_string(""));
                Ok(build_term!(pool,
                    (and
                        (not (= {t.clone()} {empty.clone()}))
                        {quantifier.clone()}
                    )
                ))
            } else {
                unreachable!()
            }
        }
        Term::Op(Operator::ReConcat, args) => {
            match_term_err!(
                 (forall ...
                     (or
                         (< l 0)
                         (< (strlen t) l)
                         (not (strinre pref r_1))
                         (not (strinre suff r))
                     )
                 ) = &conclusion[0]
            )?;

            if let [r_1, r_2 @ ..] = &args[..] {
                let inner = build_term!(pool,
                    (or
                        (< {l.clone()} 0)
                        (< (strlen {t.clone()}) {l.clone()})
                        (not (strinre {pref.clone()} {r_1.clone()}))
                        (not (strinre {suff.clone()} {singleton_elim(pool, r_2.to_vec())}))
                    )
                );
                let quantifier = pool.add(Term::Binder(
                    Binder::Forall,
                    BindingList(vec![(l_name.clone(), int_sort.clone())]),
                    inner,
                ));
                Ok(quantifier)
            } else {
                unreachable!()
            }
        }
        _ => Err(CheckerError::TermOfWrongForm(
            "(re.* ...) or (re.++ ...)",
            r.clone(),
        )),
    }?;

    assert_eq(&conclusion[0], &expanded)
}

fn re_unfold_neg_concat_fixed(
    RuleArgs { premises, conclusion, pool, .. }: RuleArgs,
    direction: Direction,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (or
            (not (strinre t_1 r_1))
            (not (strinre t_2 r_2))
        ) = &conclusion[0]
    )?;

    let term = get_premise_term(&premises[0])?;
    let (s, r) = match_term_err!((not (strinre s r)) = term)?;

    let Term::Op(Operator::ReConcat, args) = r.as_ref() else {
        return Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone()));
    };

    let (r_1, r_2, first_str, rest_str) = match direction {
        Direction::Prefix => {
            let [r_1, r_2 @ ..] = args.as_slice() else {
                return Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone()));
            };
            let n = pool.add(Term::new_int(str_fixed_len_re(r_1)?));
            let pref = build_skolem_prefix(pool, s, &n);
            let suff = build_skolem_suffix_rem(pool, s, &n);
            (r_1, r_2.to_vec(), pref, suff)
        }
        Direction::Suffix => {
            let [r_2 @ .., r_1] = args.as_slice() else {
                return Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone()));
            };
            let n = pool.add(Term::new_int(str_fixed_len_re(r_1)?));
            let suff = build_skolem_suffix(pool, s, &n);
            let size = build_term!(pool, (- (strlen {s.clone()}) {n}));
            let pref = build_skolem_prefix(pool, s, &size);
            (r_1, r_2.to_vec(), suff, pref)
        }
    };

    let expanded = build_term!(pool,
        (or
            (not (strinre {first_str} {r_1.clone()}))
            (not (strinre {rest_str} {singleton_elim(pool, r_2)}))
        )
    );

    assert_eq(&conclusion[0], &expanded)
}

pub fn re_unfold_neg_concat_fixed_prefix(args: RuleArgs) -> RuleResult {
    re_unfold_neg_concat_fixed(args, Direction::Prefix)
}

pub fn re_unfold_neg_concat_fixed_suffix(args: RuleArgs) -> RuleResult {
    re_unfold_neg_concat_fixed(args, Direction::Suffix)
}

pub fn string_eager_reduction(
    RuleArgs {
        premises,
        conclusion,
        args,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    const ALPHABET_CARDINALITY_OVERFLOW: i32 = 0x30000;

    assert_num_premises(premises, 0)?;
    assert_num_args(args, 1)?;
    assert_clause_len(conclusion, 1)?;

    let t = &args[0];
    let alphabet_overflow = pool.add(Term::new_int(ALPHABET_CARDINALITY_OVERFLOW));

    let expected = match t.as_ref() {
        Term::Op(Operator::StrFromCode, opargs) => {
            let n = &opargs[0];
            let k = t;
            let empty = pool.add(Term::new_string(""));
            build_term!(pool,
                (ite
                    (and (<= 0 {n.clone()}) (< {n.clone()} {alphabet_overflow.clone()}))
                    (= {n.clone()} (strtocode {k.clone()}))
                    (= {k.clone()} {empty.clone()})
                )
            )
        }
        Term::Op(Operator::StrToCode, opargs) => {
            let s = &opargs[0];
            build_term!(pool,
                (ite
                    (= (strlen {s.clone()}) 1)
                    (and (>= {t.clone()} 0) (< {t.clone()} {alphabet_overflow.clone()}))
                    (= {t.clone()} (- 1))
                )
            )
        }
        Term::Op(Operator::StrToInt, _) => {
            build_term!(pool, (>= {t.clone()} (- 1)))
        }
        Term::Op(Operator::Contains, opargs) => {
            let x = &opargs[0];
            let y = &opargs[1];

            let zero = pool.add(Term::new_int(0));
            let k1_idx = pool.add(Term::Op(
                Operator::IndexOf,
                vec![x.clone(), y.clone(), zero],
            ));
            let k1 = build_skolem_prefix(pool, x, &k1_idx);

            let k2_idx = build_term!(pool, (+ (strlen {k1.clone()}) (strlen {y.clone()})));
            let k2 = build_skolem_suffix_rem(pool, x, &k2_idx);

            build_term!(pool,
                (ite
                    {t.clone()}
                    (= {x.clone()} (strconcat {k1.clone()} {y.clone()} {k2.clone()}))
                    (not (= {x.clone()} {y.clone()}))
                )
            )
        }
        Term::Op(Operator::IndexOf, opargs) => {
            let x = &opargs[0];
            let n = &opargs[2];
            build_term!(pool,
                (and
                    (or (= {t.clone()} (- 1)) (>= {t.clone()} {n.clone()}))
                    (<= {t.clone()} (strlen {x.clone()}))
                )
            )
        }
        Term::Op(Operator::StrIndexofRe, opargs) => {
            let s = &opargs[0];
            let n = &opargs[2];
            build_term!(pool,
                (and
                    (or (= {t.clone()} (- 1)) (>= {t.clone()} {n.clone()}))
                    (<= {t.clone()} (strlen {s.clone()}))
                )
            )
        }
        Term::Op(Operator::StrInRe, opargs) => {
            let s = &opargs[0];
            let r = &opargs[1];
            let fixed_len = pool.add(Term::new_int(str_fixed_len_re(r)?));
            build_term!(pool,
                (=>
                    {t.clone()}
                    (= (strlen {s.clone()}) {fixed_len.clone()})
                )
            )
        }
        _ => return Err(StringError::CannotReduceTerm(t.clone()).into()),
    };

    assert_polyeq(&conclusion[0], &expected, polyeq_time)
}

pub fn string_code_inj(
    RuleArgs {
        premises,
        conclusion,
        args,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 0)?;
    assert_num_args(args, 2)?;
    assert_clause_len(conclusion, 1)?;

    let t = &args[0];
    let s = &args[1];

    let expected = build_term!(
        pool,
        (or
            (= (strtocode {t.clone()}) (- 1))
            (not (= (strtocode {t.clone()}) (strtocode {s.clone()})))
            (= {t.clone()} {s.clone()})
        )
    );
    assert_polyeq(&conclusion[0], &expected, polyeq_time)
}

// Not supported
// Why: Skolems and sequence operator
// pub fn string_reduction(
//     RuleArgs {
//         premises,
//         conclusion,
//         args,
//         pool,
//         polyeq_time,
//         ..
//     }: RuleArgs,
// ) -> RuleResult {
//     assert_num_premises(premises, 0)?;
//     assert_num_args(args, 1)?;
//     assert_clause_len(conclusion, 1)?;
//
//     let t = &args[0];
//
//     let reduction = match t.as_ref() {
//         Term::Op(Operator::Substring, opargs) => {}
//         Term::Op(Operator::IndexOf, opargs) => {}
//         Term::Op(Operator::Replace, opargs) => {}
//         Term::Op(Operator::StrUpdate, opargs) => {}
//
//         Term::Op(Operator::Contains, opargs) => {}
//         Term::Op(Operator::StrLessEq, opargs) => {}
//         Term::Op(Operator::StrToLower, opargs) => {}
//         Term::Op(Operator::StrToUpper, opargs) => {}
//         Term::Op(Operator::StrRev, opargs) => {}
//         Term::Op(Operator::StrIndexofRe, opargs) => {}
//
//         Term::Op(Operator::StrFromInt, opargs) => {}
//         Term::Op(Operator::StrToInt, opargs) => {}
//         Term::Op(Operator::ReplaceAll, opargs) => {}
//         Term::Op(Operator::ReplaceRe, opargs) => {}
//         Term::Op(Operator::ReplaceReAll, opargs) => {}
//
//         // seq.nth is missing
//         _ => return Err(StringError::CannotReduceTerm(t.clone()).into()),
//     };
//
//     let expected = build_term!(pool, (and {reduction.clone()} (= {t.clone()} {t.clone()})));
//
//     assert_polyeq(&conclusion[0], &expected, polyeq_time)
// }

// Not supported
// Why: Sequences
// pub fn string_seq_unit_inj(
//     RuleArgs {
//         premises,
//         conclusion,
//         args,
//         pool,
//         polyeq_time,
//         ..
//     }: RuleArgs,
// ) -> RuleResult {
//     Ok(())
// }
//
// pub fn string_ext(
//     RuleArgs {
//         premises,
//         conclusion,
//         args,
//         pool,
//         polyeq_time,
//         ..
//     }: RuleArgs,
// ) -> RuleResult {
//     Ok(())
// }

// After running cvc5 on the strings SMT-LIB benchmarks, I found that several additional ProofRules
// and ProofRewriteRules, besides those already listed here, were not yet implemented. I list them
// below. Ideally, once all of them are covered and cvc5 is fully instrumented to generate Alethe
// proofs within the CPC calculus, all string proofs should be fully checkable.

// ProofRewriteRules missing
// arith-string-pred-safe-approx
// str-in-re-eval
// arith-string-pred-entail
// re-loop-elim
// re-inter-inclusion
// str-ctn-multiset-subset
// str-in-re-concat-star-char
// str-overlap-endpoints-ctn
// str-in-re-consume
// str-overlap-endpoints-replace
// str-replace-re-all-eval
// str-replace-re-eval
// str-overlap-split-ctn
// re-union-inclusion

// ProofRewriteRules missing that do not appear on SMT-LIB benchmarks
// str-in-re-sigma
// str-in-re-sigma-star
// str-indexof-re-eval
// str-overlap-endpoints-indexof
// re-eq-elim
// seq-eval-op
