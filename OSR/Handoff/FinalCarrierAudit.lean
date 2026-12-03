import OSR.Handoff.FinalCarrierEmpty
import OSR.Handoff.FinalCarrierPrincipal

open OSR OSR.Calculus OSR.Registry OSR.FinalCarrier
namespace OSR.FinalCarrier.Tests

private def issues (R : CRule) : List String :=
  R.symbols.filterMap fun sym =>
    if (Registry.mappingAssurance [sym] .complex).certifiable then none else some (sym.cd ++ "#" ++ sym.name)

private def orderedGuards (R : CRule) : Bool :=
  (R.conditions.flatMap Cond.symbols).any fun sym =>
    sym.cd == "relation1" && (sym.name == "gt" || sym.name == "geq" || sym.name == "lt" || sym.name == "leq")

example : (Registry.mappingAssurance IntegrationNum1.rubi4123r8Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards IntegrationNum1.rubi4123r8Nondeg = false := by decide
example : (issues IntegrationNum1.rubi4123r8Nondeg).eraseDups.toFinset = ({"arith1#root"} : Finset String) := by decide

example : EmptyInput IntegrationNum1.rubi4123r8Nondeg := rubi4123r8_original_empty
example : IntegrationNum1.rubi4123r8Nondeg.Holds .complex := rubi4123r8_original_vacuous
example : ¬ claim IntegrationNum1.rubi4123r8Nondeg := rubi4123r8_original_counterexample

example : (Registry.mappingAssurance Reauth.rubi4123r8Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards Reauth.rubi4123r8Nondeg = false := by decide
example : (issues Reauth.rubi4123r8Nondeg).eraseDups.toFinset = ({"arith1#root"} : Finset String) := by decide

example : EmptyInput Reauth.rubi4123r8Nondeg := rubi4123r8_proposed_empty
example : Reauth.rubi4123r8Nondeg.Holds .complex := rubi4123r8_proposed_vacuous
example : ¬ claim Reauth.rubi4123r8Nondeg := rubi4123r8_proposed_counterexample

example : (Registry.mappingAssurance IntegrationNum1.rubi4521r24Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards IntegrationNum1.rubi4521r24Nondeg = false := by decide
example : (issues IntegrationNum1.rubi4521r24Nondeg).eraseDups.toFinset = ({"arith1#root","transc1#csc"} : Finset String) := by decide

example : EmptyInput IntegrationNum1.rubi4521r24Nondeg := rubi4521r24_original_empty
example : IntegrationNum1.rubi4521r24Nondeg.Holds .complex := rubi4521r24_original_vacuous
example : ¬ claim IntegrationNum1.rubi4521r24Nondeg := rubi4521r24_original_counterexample

example : (Registry.mappingAssurance Reauth.rubi4521r24Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards Reauth.rubi4521r24Nondeg = false := by decide
example : (issues Reauth.rubi4521r24Nondeg).eraseDups.toFinset = ({"arith1#root","transc1#csc"} : Finset String) := by decide

example : EmptyInput Reauth.rubi4521r24Nondeg := rubi4521r24_proposed_empty
example : Reauth.rubi4521r24Nondeg.Holds .complex := rubi4521r24_proposed_vacuous
example : ¬ claim Reauth.rubi4521r24Nondeg := rubi4521r24_proposed_counterexample

example : (Registry.mappingAssurance IntegrationNum1.rubi4522r20Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards IntegrationNum1.rubi4522r20Nondeg = false := by decide
example : (issues IntegrationNum1.rubi4522r20Nondeg).eraseDups.toFinset = ({"arith1#root","transc1#csc"} : Finset String) := by decide

example : EmptyInput IntegrationNum1.rubi4522r20Nondeg := rubi4522r20_original_empty
example : IntegrationNum1.rubi4522r20Nondeg.Holds .complex := rubi4522r20_original_vacuous
example : ¬ claim IntegrationNum1.rubi4522r20Nondeg := rubi4522r20_original_counterexample

example : (Registry.mappingAssurance Reauth.rubi4522r20Nondeg.symbols .complex).key = "unsupported" := by decide
example : orderedGuards Reauth.rubi4522r20Nondeg = false := by decide
example : (issues Reauth.rubi4522r20Nondeg).eraseDups.toFinset = ({"arith1#root","transc1#csc"} : Finset String) := by decide

example : EmptyInput Reauth.rubi4522r20Nondeg := rubi4522r20_proposed_empty
example : Reauth.rubi4522r20Nondeg.Holds .complex := rubi4522r20_proposed_vacuous
example : ¬ claim Reauth.rubi4522r20Nondeg := rubi4522r20_proposed_counterexample

end OSR.FinalCarrier.Tests

