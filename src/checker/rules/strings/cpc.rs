use super::super::{
    RuleArgs, RuleResult, assert_clause_len, assert_eq, assert_num_args, assert_num_premises,
    get_premise_term,
};
use crate::{
    ast::{
        Binder, BindingList, Constant, Operator, Rc, Sort, Term, build_term, match_term_err,
        pool::Pool,
    },
    checker::{
        error::{CheckerError, err},
        rules::{
            assert_polyeq,
            strings::helpers::{
                build_skolem_prefix, build_skolem_suffix, build_skolem_suffix_rem,
                build_skolem_unify_split_prefix, build_skolem_unify_split_suffix,
                build_str_suffix_len, concat, concat_extract, expand_string_constants, is_prefix,
                is_prefix_or_suffix, is_suffix, overlap, singleton_elim, str_fixed_len_re,
                string_check_length_one, string_concat_flatten, strip_prefix_or_suffix,
            },
        },
    },
};

/// Helper function for implementing the `re_kleene_unfold_pos` and `re_concat_unfold_pos` rules.
///
/// Internally handles the generation of the Skolem term resulting from `re_unfold_pos_component`,
/// as well as the recursive step `re_unfold_pos_concat_recursive` to produce the resulting term.
pub fn re_unfold_pos_concat(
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

    let (ss, ts) = strip_prefix_or_suffix(pool, s.clone(), t.clone(), rev, polyeq_time)?;
    let ss_concat = concat(pool, ss);
    let ts_concat = concat(pool, ts);
    let expected = build_term!(
        pool,
        (= {ss_concat.clone()} {ts_concat.clone()})
    );

    let expanded = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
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

    let s_1 = is_prefix_or_suffix(pool, s.clone(), s_1.clone(), rev, polyeq_time)?;
    let t_1 = is_prefix_or_suffix(pool, t.clone(), t_1.clone(), rev, polyeq_time)?;
    let s_concat = concat(pool, s_1);
    let t_concat = concat(pool, t_1);
    let expected = build_term!(
        pool,
        (= {s_concat.clone()} {t_concat.clone()})
    );

    let expanded = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_csplit_prefix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_1 x) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_1 = match_term_err!((not (= (strlen t_1) 0)) = length)?;

    let s_flat = string_concat_flatten(pool, s.clone());
    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if s_flat.is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_prefix(pool, t.clone(), t_1.clone(), polyeq_time)?;
    let mut right_eq: Vec<Rc<Term>> = vec![];
    if let Some(c) = s_flat.first() {
        string_check_length_one(c.clone())?;
        right_eq.push(c.clone());
        let n = pool.add(Term::new_int(1));
        right_eq.push(build_skolem_suffix_rem(pool, t_1.clone(), n).clone());
    }

    let t_1 = expand_string_constants(pool, t_1);
    let right_eq_concat = concat(pool, right_eq);
    let expected = build_term!(
        pool,
        (= {t_1.clone()} {right_eq_concat.clone()})
    );

    let expanded = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_csplit_suffix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_2 x) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_2 = match_term_err!((not (= (strlen t_2) 0)) = length)?;

    let s_flat = string_concat_flatten(pool, s.clone());
    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if s_flat.is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_suffix(pool, t.clone(), t_2.clone(), polyeq_time)?;
    let mut right_eq: Vec<Rc<Term>> = vec![];
    if let Some(c) = s_flat.last() {
        string_check_length_one(c.clone())?;
        let n = build_term!(pool, (- (strlen {t_2.clone()}) 1));
        right_eq.push(build_skolem_prefix(pool, t_2.clone(), n).clone());
        right_eq.push(c.clone());
    }

    let t_2 = expand_string_constants(pool, t_2);
    let right_eq_concat = concat(pool, right_eq);
    let expected = build_term!(
        pool,
        (= {t_2.clone()} {right_eq_concat.clone()})
    );

    let expanded = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_split_prefix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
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
    let (t_1, s_1) = match_term_err!((not (= (strlen t_1) (strlen s_1))) = length)?;

    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if string_concat_flatten(pool, s.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_prefix(pool, t.clone(), t_1.clone(), polyeq_time)?;
    is_prefix(pool, s.clone(), s_1.clone(), polyeq_time)?;
    let t_1 = expand_string_constants(pool, t_1);
    let s_1 = expand_string_constants(pool, s_1);
    let r = build_skolem_unify_split_prefix(pool, t_1.clone(), s_1.clone());

    let or = build_term!(
        pool,
        (or
            (=
                {t_1.clone()}
                (strconcat {s_1.clone()} {r.clone()})
            )
            (=
                {s_1.clone()}
                (strconcat {t_1.clone()} {r.clone()})
            )
        )
    );

    let empty = pool.add(Term::new_string(""));
    let expanded = build_term!(
        pool,
        (and
            {or.clone()}
            (not (= {r.clone()} {empty.clone()}))
            (> (strlen {r.clone()}) 0)
        )
    );

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_split_suffix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (and
            (or (= t_2 x) (= s_2 y))
            (not (= r ""))
            (> (strlen r) 0)
        ) = &conclusion[0]
    )?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let (t_2, s_2) = match_term_err!((not (= (strlen t_2) (strlen s_2))) = length)?;

    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if string_concat_flatten(pool, s.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_suffix(pool, t.clone(), t_2.clone(), polyeq_time)?;
    is_suffix(pool, s.clone(), s_2.clone(), polyeq_time)?;
    let t_2 = expand_string_constants(pool, t_2);
    let s_2 = expand_string_constants(pool, s_2);
    let r = build_skolem_unify_split_suffix(pool, t_2.clone(), s_2.clone());

    let or = build_term!(
        pool,
        (or
            (=
                {t_2.clone()}
                (strconcat {r.clone()} {s_2.clone()})
            )
            (=
                {s_2.clone()}
                (strconcat {r.clone()} {t_2.clone()})
            )
        )
    );

    let empty = pool.add(Term::new_string(""));
    let expanded = build_term!(
        pool,
        (and
            {or.clone()}
            (not (= {r.clone()} {empty.clone()}))
            (> (strlen {r.clone()}) 0)
        )
    );

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_lprop_prefix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (and
            (= t_1 x)
            (not (= r ""))
            (> (strlen r) 0)
        ) = &conclusion[0]
    )?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let (t_1, s_1) = match_term_err!((> (strlen t_1) (strlen s_1)) = length)?;

    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if string_concat_flatten(pool, s.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_prefix(pool, t.clone(), t_1.clone(), polyeq_time)?;
    is_prefix(pool, s.clone(), s_1.clone(), polyeq_time)?;
    let t_1 = expand_string_constants(pool, t_1);
    let s_1 = expand_string_constants(pool, s_1);
    let r = build_skolem_unify_split_prefix(pool, t_1.clone(), s_1.clone());

    let eq = build_term!(pool, (strconcat {s_1.clone()} {r.clone()}));
    let empty = pool.add(Term::new_string(""));
    let expanded = build_term!(
        pool,
        (and
            (= {t_1.clone()} {eq.clone()})
            (not (= {r.clone()} {empty.clone()}))
            (> (strlen {r.clone()}) 0)
        )
    );

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_lprop_suffix(
    RuleArgs {
        premises,
        conclusion,
        pool,
        polyeq_time,
        ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (and
            (= t_2 x)
            (not (= r ""))
            (> (strlen r) 0)
        ) = &conclusion[0]
    )?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let (t_2, s_2) = match_term_err!((> (strlen t_2) (strlen s_2)) = length)?;

    if string_concat_flatten(pool, t.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", t.clone()));
    }
    if string_concat_flatten(pool, s.clone()).is_empty() {
        return Err(CheckerError::TermOfWrongForm("(str.++ ...)", s.clone()));
    }

    is_suffix(pool, t.clone(), t_2.clone(), polyeq_time)?;
    is_suffix(pool, s.clone(), s_2.clone(), polyeq_time)?;
    let t_2 = expand_string_constants(pool, t_2);
    let s_2 = expand_string_constants(pool, s_2);
    let r = build_skolem_unify_split_suffix(pool, t_2.clone(), s_2.clone());

    let eq = build_term!(pool, (strconcat {r.clone()} {s_2.clone()}));
    let empty = pool.add(Term::new_string(""));
    let expanded = build_term!(
        pool,
        (and
            (= {t_2.clone()} {eq.clone()})
            (not (= {r.clone()} {empty.clone()}))
            (> (strlen {r.clone()}) 0)
        )
    );

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_cprop_prefix(RuleArgs { premises, conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_1 (strconcat t_3 r)) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_1 = match_term_err!((not (= (strlen t_1) 0)) = length)?;

    let (t_arg1, t_arg2, _) = match_term_err!((strconcat t1 t2 t3) = t)?;

    assert_eq(t_arg1, t_1)?;

    let empty = pool.add(Term::new_string(""));
    let ss = match s.as_ref() {
        Term::Const(Constant::String(text)) => {
            if text.is_empty() {
                return Err(CheckerError::ExpectedToNotBeEmpty(s.clone()));
            }
            vec![s.clone(), empty.clone()]
        }
        Term::Op(Operator::StrConcat, args) => args.clone(),
        _ => return Err(CheckerError::TermOfWrongForm("(str.++ s1 s2)", s.clone())),
    };

    for w in [t_arg2, &ss[0]] {
        w.as_string_err()?;
    }
    let sc = string_concat_flatten(pool, ss[0].clone());
    if sc.is_empty() {
        return Err(CheckerError::ExpectedToNotBeEmpty(ss[0].clone()));
    }
    let sc_tail = sc[1..].to_vec();

    let t_2_flat = string_concat_flatten(pool, t_arg2.clone());

    let v = 1 + overlap(&sc_tail, &t_2_flat);
    let v = pool.add(Term::new_int(v));
    let oc = build_skolem_prefix(pool, ss[0].clone(), v);
    let oc_len = build_term!(pool, (strlen {oc.clone()}));

    let r = build_skolem_suffix_rem(pool, t_1.clone(), oc_len);
    let expanded = build_term!(pool, (= {t_1.clone()} (strconcat {oc.clone()} {r.clone()})));

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
}

pub fn concat_cprop_suffix(RuleArgs { premises, conclusion, pool, .. }: RuleArgs) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!((= t_2 (strconcat r t_3)) = &conclusion[0])?;

    let terms = get_premise_term(&premises[0])?;
    let length = get_premise_term(&premises[1])?;
    let (t, s) = match_term_err!((= t s) = terms)?;
    let t_2 = match_term_err!((not (= (strlen t_2) 0)) = length)?;

    let (_, t_arg2, t_arg3) = match_term_err!((strconcat t1 t2 t3) = t)?;

    assert_eq(t_arg3, t_2)?;

    let empty = pool.add(Term::new_string(""));
    let ss = match s.as_ref() {
        Term::Const(Constant::String(text)) => {
            if text.is_empty() {
                return Err(CheckerError::ExpectedToNotBeEmpty(s.clone()));
            }
            vec![empty.clone(), s.clone()]
        }
        Term::Op(Operator::StrConcat, args) => args.clone(),
        _ => return Err(CheckerError::TermOfWrongForm("(str.++ s1 s2)", s.clone())),
    };

    let w_2 = &ss[ss.len() - 1];
    for w in [t_arg2, w_2] {
        w.as_string_err()?;
    }
    let mut sc = string_concat_flatten(pool, w_2.clone());
    if sc.is_empty() {
        return Err(CheckerError::ExpectedToNotBeEmpty(w_2.clone()));
    }
    sc.reverse();
    let sc_tail = &sc[1..];

    let mut t_2_flat = string_concat_flatten(pool, t_arg2.clone());
    t_2_flat.reverse();

    let v = 1 + overlap(sc_tail, &t_2_flat);
    let v = pool.add(Term::new_int(v));
    let oc = build_str_suffix_len(pool, w_2.clone(), v);

    let rhs = build_term!(pool, (- (strlen {t_2.clone()}) (strlen {oc.clone()})));
    let r = build_skolem_prefix(pool, t_2.clone(), rhs.clone());
    let expanded = build_term!(pool, (= {t_2.clone()} (strconcat {r.clone()} {oc.clone()})));

    let expanded = expand_string_constants(pool, &expanded);
    let expected = expand_string_constants(pool, &conclusion[0]);

    assert_eq(&expected, &expanded)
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

    let split = if rev {
        build_term!(pool, (- (strlen {t.clone()}) {n.clone()}))
    } else {
        n.clone()
    };
    let w_1 = build_skolem_prefix(pool, t.clone(), split.clone());
    let w_2 = build_skolem_suffix_rem(pool, t.clone(), split);
    let len_term = if rev { w_2.clone() } else { w_1.clone() };

    let expanded = build_term!(
            pool,
            (and
                (= {t.clone()} (strconcat {w_1.clone()} {w_2.clone()}))
                (= (strlen {len_term.clone()}) {n.clone()})
            )
    );

    assert_polyeq(&conclusion[0], &expanded, polyeq_time)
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

pub fn re_inter(
    RuleArgs {
        premises, conclusion, polyeq_time, ..
    }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 2)?;
    assert_clause_len(conclusion, 1)?;

    let (x_conc, s_conc, t_conc) = match_term_err!((strinre x (reinter s t)) = &conclusion[0])?;

    let t_1 = get_premise_term(&premises[0])?;
    let t_2 = get_premise_term(&premises[1])?;
    let (x_1, s) = match_term_err!((strinre x s) = t_1)?;
    let (x_2, t) = match_term_err!((strinre x t) = t_2)?;

    assert_polyeq(x_conc, x_1, polyeq_time)?;
    assert_polyeq(x_conc, x_2, polyeq_time)?;

    assert_eq(s_conc, s)?;
    assert_eq(t_conc, t)?;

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
                let concat_args = concat_extract(k.clone());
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
            let concat_args = concat_extract(tk.clone());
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
    let pref = build_skolem_prefix(pool, t.clone(), l.clone());
    let suff = build_skolem_suffix_rem(pool, t.clone(), l.clone());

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

pub fn re_unfold_neg_concat_fixed_prefix(
    RuleArgs { premises, conclusion, pool, .. }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (or
            (not (strinre pref r_1))
            (not (strinre suff r_2))
        ) = &conclusion[0]
    )?;

    let term = get_premise_term(&premises[0])?;
    let (s, r) = match_term_err!((not (strinre s r)) = term)?;

    let expanded = if let Term::Op(Operator::ReConcat, args) = r.as_ref() {
        if let [r_1, r_2 @ ..] = &args[..] {
            let n = Term::new_int(str_fixed_len_re(pool, r_1.clone())?);
            let n = pool.add(n);
            let pref = build_skolem_prefix(pool, s.clone(), n.clone());
            let suff = build_skolem_suffix_rem(pool, s.clone(), n.clone());
            Ok(build_term!(pool,
                (or
                    (not (strinre {pref.clone()} {r_1.clone()}))
                    (not (strinre {suff.clone()} {singleton_elim(pool, r_2.to_vec())}))
                )
            ))
        } else {
            unreachable!()
        }
    } else {
        Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone()))
    }?;

    assert_eq(&conclusion[0], &expanded)
}

pub fn re_unfold_neg_concat_fixed_suffix(
    RuleArgs { premises, conclusion, pool, .. }: RuleArgs,
) -> RuleResult {
    assert_num_premises(premises, 1)?;
    assert_clause_len(conclusion, 1)?;

    match_term_err!(
        (or
            (not (strinre suff r_1))
            (not (strinre pref r_2))
        ) = &conclusion[0]
    )?;

    let term = get_premise_term(&premises[0])?;
    let (s, r) = match_term_err!((not (strinre s r)) = term)?;

    let expanded = if let Term::Op(Operator::ReConcat, args) = r.as_ref() {
        let mut args_rev = args.clone();
        args_rev.reverse();

        if let [r_1, r_2 @ ..] = &args_rev[..] {
            let n = Term::new_int(str_fixed_len_re(pool, r_1.clone())?);
            let n = pool.add(n);
            let suff = build_skolem_suffix(pool, s.clone(), n.clone());
            let size = build_term!(pool, (- (strlen {s.clone()}) {n.clone()}));
            let pref = build_skolem_prefix(pool, s.clone(), size.clone());
            let mut r_2_rev = r_2.to_vec();
            r_2_rev.reverse();
            Ok(build_term!(pool,
                (or
                    (not (strinre {suff.clone()} {r_1.clone()}))
                    (not (strinre {pref.clone()} {singleton_elim(pool, r_2_rev.clone())}))
                )
            ))
        } else {
            unreachable!()
        }
    } else {
        Err(CheckerError::TermOfWrongForm("(re.++ ...)", r.clone()))
    }?;

    assert_eq(&conclusion[0], &expanded)
}
