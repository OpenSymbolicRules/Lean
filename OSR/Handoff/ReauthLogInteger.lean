module

public import OSR.Handoff.ReauthLogLocal
public import OSR.Handoff.NextMiscRealLogsBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.ReauthLog

/-- Standard OSR integer membership, applied to the coefficient of the logarithm. -/
def integerRate : Cond := .int (.app2 .mul (.var "b") (.var "d"))

private noncomputable def shifted (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (-1)
  else if s = "c" then -env "c" else env s

/-- Integer frequency cancels the jump when the logarithm is read using the opposite ray. -/
private theorem shift_hyper (a b d w : ℂ) (j : ℤ) (hj : b*d = (j : ℂ)) (hw : w ≠ 0) :
    Interp.complex.fn .sinh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      Interp.complex.fn .sinh (d*(a+b*Complex.log w)) ∧
    Interp.complex.fn .cosh (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
      Interp.complex.fn .cosh (d*(a+b*Complex.log w)) := by
  have he :
      Complex.exp (d*((a+b*Complex.log (-1))+b*Complex.log (-w))) =
        Complex.exp (d*(a+b*Complex.log w)) := by
    have old : d*(a+b*Complex.log w) = d*a + (j:ℂ)*Complex.log w := by rw [← hj]; ring
    have new : d*((a+b*Complex.log (-1))+b*Complex.log (-w)) =
        d*a + ((j:ℂ)*Complex.log (-1)+(j:ℂ)*Complex.log (-w)) := by rw [← hj]; ring
    rw [new, old, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
      Complex.exp_log (by norm_num : (-1:ℂ) ≠ 0), Complex.exp_log (neg_ne_zero.mpr hw),
      Complex.exp_log hw, ← mul_zpow, neg_one_mul, neg_neg]
  change Complex.sinh _ = Complex.sinh _ ∧ Complex.cosh _ = Complex.cosh _
  simp only [Complex.sinh, Complex.cosh, Complex.exp_neg, he, and_self]

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rubi678r13IntegerRate : CRule :=
  { rubi678r13Nondeg with
    conditions := integerRate :: rubi678r13Nondeg.conditions }

/-- The source identity and both sides of the transformation are preserved. -/
example : rubi678r13IntegerRate.id = rubi678r13Nondeg.id ∧ rubi678r13IntegerRate.legacyId = rubi678r13Nondeg.legacyId ∧
    rubi678r13IntegerRate.body = rubi678r13Nondeg.body ∧ rubi678r13IntegerRate.result = rubi678r13Nondeg.result :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rubi678r13IntegerRate_real : rubi678r13IntegerRate.Holds .real := by
  intro env hc
  exact OSR.NextMisc.rubi678r13Nondeg_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

set_option maxHeartbeats 1600000 in
theorem rubi678r13IntegerRate_complex : rubi678r13IntegerRate.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) rubi678r13Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ rubi678r13Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards integerRate (List.mem_cons_self ..)
  simp [integerRate, Cond.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (Interp.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval Interp.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane
  · exact rubi678r13Nondeg_complex_onBranch env hc t ht hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r13Nondeg, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [rubi678r13Nondeg, Defined, eval, hn] at hv
    change Interp.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := shift_hyper (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Cond) (hg : g ∈ rubi678r13Nondeg.conditions) : g.Holds Interp.complex (shifted env) := by
    have hold := hc g hg
    simp [rubi678r13Nondeg] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval Interp.complex (Function.update (shifted env) "x" t) logArg ∈ Complex.slitPlane := by
    trigSimp [logArg, eval, shifted, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : Interp.complex.lnDefined (-w) ↔ Interp.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (shifted env) "x" v) rubi678r13Nondeg.body := by
    filter_upwards [hF] with v hv
    trigSimp [rubi678r13IntegerRate, rubi678r13Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := rubi678r13Nondeg_complex_onBranch (shifted env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rubi678r13IntegerRate, rubi678r13Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval Interp.complex (Function.update (shifted env) "x" t) rubi678r13Nondeg.body =
        eval Interp.complex (Function.update env "x" t) rubi678r13Nondeg.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [rubi678r13Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rubi678r13IntegerRate, rubi678r13Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]

/-- Separate branch-neutral specialization. The real parent remains available with its original guards. -/
def rubi678r14IntegerRate : CRule :=
  { rubi678r14Nondeg with
    conditions := integerRate :: rubi678r14Nondeg.conditions }

/-- The source identity and both sides of the transformation are preserved. -/
example : rubi678r14IntegerRate.id = rubi678r14Nondeg.id ∧ rubi678r14IntegerRate.legacyId = rubi678r14Nondeg.legacyId ∧
    rubi678r14IntegerRate.body = rubi678r14Nondeg.body ∧ rubi678r14IntegerRate.result = rubi678r14Nondeg.result :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rubi678r14IntegerRate_real : rubi678r14IntegerRate.Holds .real := by
  intro env hc
  exact OSR.NextMisc.rubi678r14Nondeg_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

set_option maxHeartbeats 1600000 in
theorem rubi678r14IntegerRate_complex : rubi678r14IntegerRate.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) rubi678r14Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ rubi678r14Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have jj := guards integerRate (List.mem_cons_self ..)
  simp [integerRate, Cond.Holds, Defined, eval] at jj
  obtain ⟨j,hj⟩ := jj
  have ej := (Interp.complex.toInt?_eq _ _).mp hj
  by_cases ht : eval Interp.complex (Function.update env "x" t) logArg ∈ Complex.slitPlane
  · exact rubi678r14Nondeg_complex_onBranch env hc t ht hF
  rcases hn : Interp.complex.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi678r14Nondeg, Defined, eval, hn] at h
  have hNZ : ∀ᶠ v in 𝓝 t, env "c"*v^n ≠ 0 := by
    filter_upwards [hF] with v hv
    trigSimp [rubi678r14Nondeg, Defined, eval, hn] at hv
    change Interp.complex.lnDefined _
    tauto
  have hs (v : ℂ) (hw : env "c"*v^n ≠ 0) := shift_hyper (env "a") (env "b") (env "d") _ j ej hw
  have hshiftg (g : Cond) (hg : g ∈ rubi678r14Nondeg.conditions) : g.Holds Interp.complex (shifted env) := by
    have hold := hc g hg
    simp [rubi678r14Nondeg] at hg
    rcases hg with rfl | rfl <;> exact hold
  have hray : eval Interp.complex (Function.update (shifted env) "x" t) logArg ∈ Complex.slitPlane := by
    trigSimp [logArg, eval, shifted, hn, neg_mul] at ht ⊢
    exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hNZ.self_of_nhds).resolve_left ht
  have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
  have lnflip (w : ℂ) : Interp.complex.lnDefined (-w) ↔ Interp.complex.lnDefined w :=
    neg_ne_zero
  have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
  have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
  have hshiftF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (shifted env) "x" v) rubi678r14Nondeg.body := by
    filter_upwards [hF] with v hv
    trigSimp [rubi678r14IntegerRate, rubi678r14Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  obtain ⟨hd, hh⟩ := rubi678r14Nondeg_complex_onBranch (shifted env) hshiftg t hray hshiftF
  constructor
  · filter_upwards [hd] with v hv
    trigSimp [rubi678r14IntegerRate, rubi678r14Nondeg, Defined, eval, shifted, hn, neg_mul, lnflip, sinhDef, coshDef] at hv ⊢
    exact hv
  · have eqF : eval Interp.complex (Function.update (shifted env) "x" t) rubi678r14Nondeg.body =
        eval Interp.complex (Function.update env "x" t) rubi678r14Nondeg.body := by
      obtain ⟨s,c⟩ := hs t hNZ.self_of_nhds
      trigSimp [rubi678r14Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]
    rw [eqF] at hh
    apply hh.congr_of_eventuallyEq
    filter_upwards [hNZ] with v hv
    obtain ⟨s,c⟩ := hs v hv
    trigSimp [rubi678r14IntegerRate, rubi678r14Nondeg, eval, shifted, hn, neg_mul, lnEval, s,c]

end OSR.ReauthLog
#print axioms OSR.ReauthLog.rubi678r13IntegerRate_real
#print axioms OSR.ReauthLog.rubi678r13IntegerRate_complex
#print axioms OSR.ReauthLog.rubi678r14IntegerRate_real
#print axioms OSR.ReauthLog.rubi678r14IntegerRate_complex
