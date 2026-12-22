module

public import OSR.IntegrationNum1.Hyperbolic
public import OSR.Handoff.ReauthLogInteger

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology
namespace OSR.ReauthLog

/-- The logarithm has either integer frequency or constant input. -/
def branchSafe : Cond := .or integerRate (.eq (.var "n") (.int 0))

private noncomputable def reset (env : String → ℂ) (s : String) : ℂ :=
  if s = "a" then env "a" + env "b" * Complex.log (env "c")
  else if s = "c" then 1 else env s

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi678r13BranchSafe : CRule :=
  { rubi678r13Nondeg with
    conditions := branchSafe :: rubi678r13Nondeg.conditions }

/-- The source identity and both sides of the transformation are preserved. -/
example : rubi678r13BranchSafe.id = rubi678r13Nondeg.id ∧ rubi678r13BranchSafe.legacyId = rubi678r13Nondeg.legacyId ∧
    rubi678r13BranchSafe.body = rubi678r13Nondeg.body ∧ rubi678r13BranchSafe.result = rubi678r13Nondeg.result :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rubi678r13BranchSafe_real : rubi678r13BranchSafe.Holds .real := by
  intro env hc
  exact OSR.NextMisc.rubi678r13Nondeg_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

set_option maxHeartbeats 1600000 in
theorem rubi678r13BranchSafe_complex : rubi678r13BranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) rubi678r13Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ rubi678r13Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards branchSafe (List.mem_cons_self ..)
  change integerRate.Holds Interp.complex env ∨ (Cond.eq (.var "n") (.int 0)).Holds Interp.complex env at disj
  rcases disj with hi | hz
  · apply rubi678r13IntegerRate_complex env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Cond.Holds, Defined, eval] using hz
    have hn : Interp.complex.toInt? (env "n") = some (0 : ℤ) :=
      (Interp.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : Interp.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [rubi678r13Nondeg, Defined, eval, hn] at w
      tauto
    have hone : Interp.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : Interp.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
    have hcs (g : Cond) (hg : g ∈ rubi678r13Nondeg.conditions) : g.Holds Interp.complex (reset env) := by
      have hold := hc g hg
      simp [rubi678r13Nondeg] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval Interp.complex (Function.update (reset env) "x" t) logArg ∈ Complex.slitPlane := by
      trigSimp [logArg, eval, reset, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (reset env) "x" v) rubi678r13Nondeg.body := by
      filter_upwards [hF] with v hv
      trigSimp [rubi678r13Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := rubi678r13Nondeg_complex_onBranch (reset env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi678r13BranchSafe, rubi678r13Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval Interp.complex (Function.update (reset env) "x" t) rubi678r13Nondeg.body =
          eval Interp.complex (Function.update env "x" t) rubi678r13Nondeg.body := by
        trigSimp [rubi678r13Nondeg, eval, reset, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi678r13BranchSafe, rubi678r13Nondeg, eval, reset, hn, l1, lnEval]

/-- Keep the source expression, replacement and every nonresonance guard. -/
def rubi678r14BranchSafe : CRule :=
  { rubi678r14Nondeg with
    conditions := branchSafe :: rubi678r14Nondeg.conditions }

/-- The source identity and both sides of the transformation are preserved. -/
example : rubi678r14BranchSafe.id = rubi678r14Nondeg.id ∧ rubi678r14BranchSafe.legacyId = rubi678r14Nondeg.legacyId ∧
    rubi678r14BranchSafe.body = rubi678r14Nondeg.body ∧ rubi678r14BranchSafe.result = rubi678r14Nondeg.result :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem rubi678r14BranchSafe_real : rubi678r14BranchSafe.Holds .real := by
  intro env hc
  exact OSR.NextMisc.rubi678r14Nondeg_real env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

set_option maxHeartbeats 1600000 in
theorem rubi678r14BranchSafe_complex : rubi678r14BranchSafe.Holds .complex := by
  intro env guards t hF
  change (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env "x" v) rubi678r14Nondeg.body) at hF
  have hc (g : Cond) (hg : g ∈ rubi678r14Nondeg.conditions) := guards g (List.mem_cons_of_mem _ hg)
  have disj := guards branchSafe (List.mem_cons_self ..)
  change integerRate.Holds Interp.complex env ∨ (Cond.eq (.var "n") (.int 0)).Holds Interp.complex env at disj
  rcases disj with hi | hz
  · apply rubi678r14IntegerRate_complex env _ t hF
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hi
    · exact hc _ hg
  · have hz' : env "n" = 0 := by simpa [Cond.Holds, Defined, eval] using hz
    have hn : Interp.complex.toInt? (env "n") = some (0 : ℤ) :=
      (Interp.complex.toInt?_eq _ _).mpr (by simpa only [Int.cast_zero] using hz')
    have hlog : Interp.complex.lnDefined (env "c") := by
      have w := hF.self_of_nhds
      trigSimp [rubi678r14Nondeg, Defined, eval, hn] at w
      tauto
    have hone : Interp.complex.lnDefined (1 : ℂ) := one_ne_zero
    have l1 : Interp.complex.ln (1:ℂ) = 0 := Complex.log_one
    have lnEval (w : ℂ) : Interp.complex.ln w = Complex.log w := rfl
    have sinhDef (w : ℂ) : Interp.complex.fnDefined .sinh w := trivial
    have coshDef (w : ℂ) : Interp.complex.fnDefined .cosh w := trivial
    have hcs (g : Cond) (hg : g ∈ rubi678r14Nondeg.conditions) : g.Holds Interp.complex (reset env) := by
      have hold := hc g hg
      simp [rubi678r14Nondeg] at hg
      rcases hg with rfl | rfl <;> exact hold
    have hray : eval Interp.complex (Function.update (reset env) "x" t) logArg ∈ Complex.slitPlane := by
      trigSimp [logArg, eval, reset, hn]
    have hresetF : ∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update (reset env) "x" v) rubi678r14Nondeg.body := by
      filter_upwards [hF] with v hv
      trigSimp [rubi678r14Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    obtain ⟨hd, hh⟩ := rubi678r14Nondeg_complex_onBranch (reset env) hcs t hray hresetF
    constructor
    · filter_upwards [hd] with v hv
      trigSimp [rubi678r14BranchSafe, rubi678r14Nondeg, Defined, eval, reset, hn, hlog, hone, sinhDef, coshDef] at hv ⊢
      exact hv
    · have eqF : eval Interp.complex (Function.update (reset env) "x" t) rubi678r14Nondeg.body =
          eval Interp.complex (Function.update env "x" t) rubi678r14Nondeg.body := by
        trigSimp [rubi678r14Nondeg, eval, reset, hn, l1, lnEval]
      rw [eqF] at hh
      apply hh.congr_of_eventuallyEq
      filter_upwards with v
      trigSimp [rubi678r14BranchSafe, rubi678r14Nondeg, eval, reset, hn, l1, lnEval]

end OSR.ReauthLog
#print axioms OSR.ReauthLog.rubi678r13BranchSafe_real
#print axioms OSR.ReauthLog.rubi678r13BranchSafe_complex
#print axioms OSR.ReauthLog.rubi678r14BranchSafe_real
#print axioms OSR.ReauthLog.rubi678r14BranchSafe_complex
