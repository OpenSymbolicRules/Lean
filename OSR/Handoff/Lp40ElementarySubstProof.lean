module

public import OSR.Handoff.Lp40ElementarySubst

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40Elementary
set_option linter.unusedSimpArgs false

private theorem scale {K : Type} [Field K] (a d t : K) (n : ℤ)
    (ht : t ≠ 0) (hn : (n : K) ≠ 0) (hd : d ≠ 0) :
    (n : K)⁻¹ * ((a * (t^n * d)⁻¹) * ((n : K) * t^(n-1))) =
      a * (t * d)⁻¹ := by
  rw [zpow_sub₀ ht, zpow_one]
  have hpow := zpow_ne_zero n ht
  field_simp

private theorem subst_proof {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : Interp K) (opened : IsOpen {v | I.lnDefined v}) : r314c10.HoldsIn I := by
  intro env guards t source
  have neg : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have cond := guards _ (show r314c10.conditions[0]! ∈ r314c10.conditions by simp [r314c10])
  norm_num [r314c10, Cond.Holds, Defined, eval, neg] at cond
  obtain ⟨enn, j, hj⟩ := cond
  have origin := source.self_of_nhds
  norm_num [r314c10, Defined, eval, neg] at origin
  obtain ⟨⟨⟨n, hn, _⟩, hlog⟩, ⟨r, hr, _⟩, ht, hden⟩ := origin
  simp only [hn,hr] at hlog hden
  have nval := (I.toInt?_eq _ _).1 hn
  have rval := (I.toInt?_eq _ _).1 hr
  have jval := (I.toInt?_eq _ _).1 hj
  have nz : (n : K) ≠ 0 := nval ▸ enn
  have product : r = n*j := by
    rw [nval,rval] at jval
    field_simp [nz] at jval
    exact_mod_cast (show (r:K) = (n:K)*(j:K) by linear_combination jval)
  have fibre : (t^n)^j = t^r := by rw [← zpow_mul, product]
  have htn : t^n ≠ 0 := zpow_ne_zero n ht
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [r314c10, List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards [source] with v hv
      norm_num [r314c10, Defined, eval, neg, hn] at hv ⊢
      tauto
    · have hln : ∀ᶠ u in 𝓝 (t^n), I.lnDefined (env "c" * u) :=
        (show ContinuousAt (fun u : K => env "c" * u) (t^n) by fun_prop)
          (opened.mem_nhds hlog)
      have hd : ∀ᶠ u in 𝓝 (t^n), env "d" + env "e" * u^j ≠ 0 :=
        ((hasDerivAt_zpow j (t^n) (Or.inl htn)).continuousAt.const_mul _ |>.const_add _).eventually_ne (by rwa [fibre])
      change ∀ᶠ u in 𝓝 (substAt I env r314c10.substs "x" "I1" t), Defined I (Function.update env "x" u) r314c10.integrals[0]!.2
      have center : substAt I env r314c10.substs "x" "I1" t = t^n := by
        norm_num [r314c10,substAt,eval,hn]
      rw [center]
      filter_upwards [hln, hd, (isOpen_ne.mem_nhds htn)] with u hlog' hden' hu
      norm_num [r314c10,Defined,eval,neg,hn,hj,enn,hlog',hu,hden']
  · intro Φ hΦ
    have d := hΦ _ (show r314c10.integrals[0]! ∈ r314c10.integrals by simp [r314c10])
    change HasDerivAt (Φ "I1") (eval I (Function.update env "x" (substAt I env r314c10.substs "x" "I1" t)) r314c10.integrals[0]!.2) (substAt I env r314c10.substs "x" "I1" t) at d
    have center : substAt I env r314c10.substs "x" "I1" t = t^n := by norm_num [r314c10,substAt,eval,hn]
    rw [center] at d
    norm_num [r314c10, eval, neg, hj, fibre] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [r314c10, substEnv, Defined, eval, neg, enn]
    · change HasDerivAt (fun v => eval I (substEnv I env ["I1"] r314c10.substs Φ "x" v) r314c10.result) (eval I (Function.update env "x" t) r314c10.body) t
      norm_num [r314c10, substEnv, substAt, eval, neg, hn, hr]
      convert ((d.comp t (hasDerivAt_zpow n t (Or.inl ht))).const_mul (env "n")⁻¹) using 1
      · rw [nval]
        rfl
      · rw [nval]
        simpa [mul_inv_rev] using (scale (env "a" + env "b" * I.ln (env "c" * t^n)) _ t n ht nz hden).symm

theorem r314c10_real : r314c10.Holds .real := subst_proof .real isOpen_Ioi
theorem r314c10_complex : r314c10.Holds .complex := subst_proof .complex isOpen_ne

#print axioms r314c10_real
#print axioms r314c10_complex
end OSR.Lp40Elementary
