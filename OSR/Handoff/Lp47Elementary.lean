module

public import OSR.Calculus
public import OSR.Export

@[expose] public section

open OSR OSR.Calculus
namespace OSR.Lp47Elementary

/-- Rubi 4.17.3.0, section 4.1.0.1, source ordinal 5. -/
def r4101c5 : CRule where
  id := "integration.release4173_4_1_0_1_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:5"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.var "m") (.int 1)), (.gt (.int (-1)) (.var "n")), (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))), (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)))]
  priority := 3130
  description := "Rubi 4.17.3.0 4.1.0.1 #5"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:5", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4101c5.conditionsOk && r4101c5.recOk := by decide

/-- Rubi 4.17.3.0, section 4.1.0.1, source ordinal 6. -/
def r4101c6 : CRule where
  id := "integration.release4173_4_1_0_1_r6"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:6"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [(.gt (.var "m") (.int 1)), (.gt (.int (-1)) (.var "n")), (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))), (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)))]
  priority := 3131
  description := "Rubi 4.17.3.0 4.1.0.1 #6"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m:6", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4101c6.conditionsOk && r4101c6.recOk := by decide

/-- Rubi 4.17.3.0, section 4.1.0.3, source ordinal 14. -/
def r4103c14 : CRule where
  id := "integration.release4173_4_1_0_3_r14"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:14"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (-1)) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.int (-1)) (.var "n")))))]
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := []
  priority := 3196
  description := "Rubi 4.17.3.0 4.1.0.3 #14"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m:14", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n.m#14", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4103c14.conditionsOk && r4103c14.recOk := by decide

/-- Rubi 4.17.3.0, section 4.1.1.1, source ordinal 10. -/
def r4111c10 : CRule where
  id := "integration.release4173_4_1_1_1_r10"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10"
  shape := .antiderivRec
  x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n")) (.pow (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.var "n")))]
  independent := ["b", "c", "d", "n"]
  conditions := [(.gt (.var "n") (.int (-1))), (.gt (.int 1) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))]
  priority := 3205
  description := "Rubi 4.17.3.0 4.1.1.1 #10"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m:10", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#10", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4111c10.conditionsOk && r4111c10.recOk := by decide

/-- Rubi 4.17.3.0, section 4.1.2.3, source ordinal 29. -/
def r4123c29 : CRule where
  id := "integration.release4173_4_1_2_3_r29"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:29"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [(.int (.var "n"))]
  priority := 3519
  description := "Rubi 4.17.3.0 4.1.2.3 #29"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m:29", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n.m#29", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4123c29.conditionsOk && r4123c29.recOk := by decide

/-- Rubi 4.17.3.0, section 4.3.2.3, source ordinal 5. -/
def r4323c5 : CRule where
  id := "integration.release4173_4_3_2_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n.m:5"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.var "g") (.var "n")) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  conditions := [(.int (.var "n"))]
  priority := 4157
  description := "Rubi 4.17.3.0 4.3.2.3 #5"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n.m:5", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.3 Tangent/4.3.2.3 (g tan)^p (a+b tan)^m (c+d tan)^n.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4323c5.conditionsOk && r4323c5.recOk := by decide

/-- Rubi 4.17.3.0, section 4.5.1.2, source ordinal 84. -/
def r4512c84 : CRule where
  id := "integration.release4173_4_5_1_2_r84"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:84"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")) (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "m", "n"]
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.var "m"))]
  priority := 4446
  description := "Rubi 4.17.3.0 4.5.1.2 #84"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:84", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m#84", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4512c84.conditionsOk && r4512c84.recOk := by decide

/-- Rubi 4.17.3.0, section 4.5.1.3, source ordinal 5. -/
def r4513c5 : CRule where
  id := "integration.release4173_4_5_1_3_r5"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:5"
  shape := .antiderivRec
  x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.pow (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "e", "f", "m"]
  conditions := []
  priority := 4453
  description := "Rubi 4.17.3.0 4.5.1.3 #5"
  provenance := { method := .derived, sources := [
    { name := "OpenSymbolicRules/Integration", locator := "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:5", revision := some "e88926cc8753aa5a610f0e4474bcbd48bd951ca7", license := some "MIT" },
    { name := "Rubi", locator := "4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m#5", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT" }] }

example : r4513c5.conditionsOk && r4513c5.recOk := by decide

end OSR.Lp47Elementary
