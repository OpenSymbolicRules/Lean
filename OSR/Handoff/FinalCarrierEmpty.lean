import OSR.Handoff.ReauthProposals
import OSR.Semantics

open OSR OSR.Calculus Filter Topology
namespace OSR.FinalCarrier

def EmptyInput (R : CRule) : Prop :=
  ∀ ρ : String → ℂ, ¬ Defined Interp.complex ρ R.body

theorem no_input_near {R : CRule} (empty : EmptyInput R) (env : String → ℂ) (t : ℂ) :
    ¬ (∀ᶠ v in 𝓝 t, Defined Interp.complex (Function.update env R.x v) R.body) :=
  fun h => empty _ h.self_of_nhds

theorem rubi4123r8_original_empty : EmptyInput IntegrationNum1.rubi4123r8Nondeg := by
  intro env
  simp [IntegrationNum1.rubi4123r8Nondeg, Defined, Interp.complex]

theorem rubi4123r8_original_vacuous : IntegrationNum1.rubi4123r8Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4123r8_original_empty env t h).elim

theorem rubi4123r8_proposed_empty : EmptyInput Reauth.rubi4123r8Nondeg := by
  intro env
  simp [Reauth.rubi4123r8Nondeg, Defined, Interp.complex]

theorem rubi4123r8_proposed_vacuous : Reauth.rubi4123r8Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4123r8_proposed_empty env t h).elim

theorem rubi4521r24_original_empty : EmptyInput IntegrationNum1.rubi4521r24Nondeg := by
  intro env
  simp [IntegrationNum1.rubi4521r24Nondeg, Defined, Interp.complex]

theorem rubi4521r24_original_vacuous : IntegrationNum1.rubi4521r24Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4521r24_original_empty env t h).elim

theorem rubi4521r24_proposed_empty : EmptyInput Reauth.rubi4521r24Nondeg := by
  intro env
  simp [Reauth.rubi4521r24Nondeg, Defined, Interp.complex]

theorem rubi4521r24_proposed_vacuous : Reauth.rubi4521r24Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4521r24_proposed_empty env t h).elim

theorem rubi4522r20_original_empty : EmptyInput IntegrationNum1.rubi4522r20Nondeg := by
  intro env
  simp [IntegrationNum1.rubi4522r20Nondeg, Defined, Interp.complex]

theorem rubi4522r20_original_vacuous : IntegrationNum1.rubi4522r20Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4522r20_original_empty env t h).elim

theorem rubi4522r20_proposed_empty : EmptyInput Reauth.rubi4522r20Nondeg := by
  intro env
  simp [Reauth.rubi4522r20Nondeg, Defined, Interp.complex]

theorem rubi4522r20_proposed_vacuous : Reauth.rubi4522r20Nondeg.Holds .complex := by
  intro env _ t h
  exact (no_input_near rubi4522r20_proposed_empty env t h).elim

end OSR.FinalCarrier
