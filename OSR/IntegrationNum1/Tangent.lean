module

public import OSR.IntegrationNum1.Provenance

@[expose] public section

/-! Strengthened RUBI variants: tangent. -/

namespace OSR.IntegrationNum1

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.IntegrationNum1.Helpers (migrated)

/-- integration.rubi_4_3_1_1_r1 with non-degeneracy conditions (numerically checked) -/
def rubi4311r1Nondeg : CRule where
  id := "integration.rubi_4_3_1_1_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12824
  description := "RUBI 4.3.1.1 #1"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#1"

/-- integration.rubi_4_3_1_1_r10 with non-degeneracy conditions (numerically checked) -/
def rubi4311r10Nondeg : CRule where
  id := "integration.rubi_4_3_1_1_r10_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12825
  description := "RUBI 4.3.1.1 #10"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#10"

/-- integration.rubi_4_3_1_1_r11 with non-degeneracy conditions (numerically checked) -/
def rubi4311r11Nondeg : CRule where
  id := "integration.rubi_4_3_1_1_r11_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13057
  description := "RUBI 4.3.1.1 #11"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:11" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#11"

/-- integration.rubi_4_3_1_1_r5 with non-degeneracy conditions (numerically checked) -/
def rubi4311r5Nondeg : CRule where
  id := "integration.rubi_4_3_1_1_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.var "x")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 13141
  description := "RUBI 4.3.1.1 #5"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#5"

/-- integration.rubi_4_3_1_1_r6 with non-degeneracy conditions (numerically checked) -/
def rubi4311r6Nondeg : CRule where
  id := "integration.rubi_4_3_1_1_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:6"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12915
  description := "RUBI 4.3.1.1 #6"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:6" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#6"

/-- integration.rubi_4_3_1_2_r1 with non-degeneracy conditions (numerically checked) -/
def rubi4312r1Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.app2 .mul (.var "a") (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "m"))) (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 18310
  description := "RUBI 4.3.1.2 #1"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#1"

/-- integration.rubi_4_3_1_2_r21 with non-degeneracy conditions (numerically checked) -/
def rubi4312r21Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.var "x")) (.var "n")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1))))) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))))))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "n", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19366
  description := "RUBI 4.3.1.2 #21"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:21" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#21"

/-- integration.rubi_4_3_1_2_r22 with non-degeneracy conditions (numerically checked) -/
def rubi4312r22Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r22_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:22"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app1 .arctanh (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))))
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 13600
  description := "RUBI 4.3.1.2 #22"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:22" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#22"

/-- integration.rubi_4_3_1_2_r23 with non-degeneracy conditions (numerically checked) -/
def rubi4312r23Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.var "m") (.int 2))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12685
  description := "RUBI 4.3.1.2 #23"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:23" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#23"

/-- integration.rubi_4_3_1_2_r24 with non-degeneracy conditions (numerically checked) -/
def rubi4312r24Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r24_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:24"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19301
  description := "RUBI 4.3.1.2 #24"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:24" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#24"

/-- integration.rubi_4_3_1_2_r25 with non-degeneracy conditions (numerically checked) -/
def rubi4312r25Nondeg : CRule where
  id := "integration.rubi_4_3_1_2_r25_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12827
  description := "RUBI 4.3.1.2 #25"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n:25" "4 Trig functions/4.3 Tangent/4.3.1.2 (d sec)^m (a+b tan)^n.m#25"

/-- integration.rubi_4_3_10_r17 with non-degeneracy conditions (numerically checked) -/
def rubi4310r17Nondeg : CRule where
  id := "integration.rubi_4_3_10_r17_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12687
  description := "RUBI 4.3.10 #17"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#17"

/-- integration.rubi_4_3_10_r5 with non-degeneracy conditions (numerically checked) -/
def rubi4310r5Nondeg : CRule where
  id := "integration.rubi_4_3_10_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12918
  description := "RUBI 4.3.10 #5"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#5"

/-- integration.rubi_4_3_11_r19 with non-degeneracy conditions (numerically checked) -/
def rubi4311r19Nondeg : CRule where
  id := "integration.rubi_4_3_11_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18025
  description := "RUBI 4.3.11 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#19"

/-- integration.rubi_4_3_11_r20 with non-degeneracy conditions (numerically checked) -/
def rubi4311r20Nondeg : CRule where
  id := "integration.rubi_4_3_11_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18046
  description := "RUBI 4.3.11 #20"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#20"

/-- integration.rubi_4_3_2_1_r19 with non-degeneracy conditions (numerically checked) -/
def rubi4321r19Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.var "x")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "b") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12831
  description := "RUBI 4.3.2.1 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:19" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#19"

/-- integration.rubi_4_3_2_1_r20 with non-degeneracy conditions (numerically checked) -/
def rubi4321r20Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int 2))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13061
  description := "RUBI 4.3.2.1 #20"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:20" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#20"

/-- integration.rubi_4_3_2_1_r21 with non-degeneracy conditions (numerically checked) -/
def rubi4321r21Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .or (.ne (.var "m") (.int 2)) (.ne (.var "a") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18644
  description := "RUBI 4.3.2.1 #21"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:21" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#21"

/-- integration.rubi_4_3_2_1_r3 with non-degeneracy conditions (numerically checked) -/
def rubi4321r3Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))))
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12690
  description := "RUBI 4.3.2.1 #3"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:3" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#3"

/-- integration.rubi_4_3_2_1_r4 with non-degeneracy conditions (numerically checked) -/
def rubi4321r4Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.var "x")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.var "I1")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12830
  description := "RUBI 4.3.2.1 #4"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:4" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#4"

/-- integration.rubi_4_3_2_1_r7 with non-degeneracy conditions (numerically checked) -/
def rubi4321r7Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .mul (.var "f") (.var "m")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.var "m")) (.int 0)]
  priority := 13147
  description := "RUBI 4.3.2.1 #7"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:7" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#7"

/-- integration.rubi_4_3_2_1_r8 with non-degeneracy conditions (numerically checked) -/
def rubi4321r8Nondeg : CRule where
  id := "integration.rubi_4_3_2_1_r8_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12922
  description := "RUBI 4.3.2.1 #8"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n:8" "4 Trig functions/4.3 Tangent/4.3.2.1 (a+b tan)^m (c+d tan)^n.m#8"

/-- integration.rubi_4_3_3_1_r18 with non-degeneracy conditions (numerically checked) -/
def rubi4331r18Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r18_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B")))) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.var "A")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))) (.app2 .add (.var "n") (.int 1))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")))) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 18657
  description := "RUBI 4.3.3.1 #18"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):18" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#18"

/-- integration.rubi_4_3_3_1_r19 with non-degeneracy conditions (numerically checked) -/
def rubi4331r19Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "B")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "d") (.var "f")) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "A")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "A")) (.var "b")) (.app2 .mul (.var "B") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))))) (.var "d")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "d"))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ne (.app2 .mul (.var "d") (.var "f")) (.int 0)]
  priority := 12683
  description := "RUBI 4.3.3.1 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):19" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#19"

/-- integration.rubi_4_3_3_1_r2 with non-degeneracy conditions (numerically checked) -/
def rubi4331r2Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 12682
  description := "RUBI 4.3.3.1 #2"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):2" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#2"

/-- integration.rubi_4_3_3_1_r21 with non-degeneracy conditions (numerically checked) -/
def rubi4331r21Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r21_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "A") (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))) (.app2 .add (.var "m") (.int 1))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.int (.var "m")) (.int (.app2 .mul (.int 2) (.var "n"))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 18673
  description := "RUBI 4.3.3.1 #21"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):21" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#21"

/-- integration.rubi_4_3_3_1_r23 with non-degeneracy conditions (numerically checked) -/
def rubi4331r23Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r23_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var "m") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n"))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "d"))) (.app2 .add (.var "m") (.var "n"))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d")) (.app2 .add (.var "m") (.var "n"))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n"))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int 0)]
  priority := 12823
  description := "RUBI 4.3.3.1 #23"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):23" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#23"

/-- integration.rubi_4_3_3_1_r4 with non-degeneracy conditions (numerically checked) -/
def rubi4331r4Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "c")) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "B")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13744
  description := "RUBI 4.3.3.1 #4"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):4" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#4"

/-- integration.rubi_4_3_3_1_r5 with non-degeneracy conditions (numerically checked) -/
def rubi4331r5Nondeg : CRule where
  id := "integration.rubi_4_3_3_1_r5_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "d")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.var "A") (.var "d"))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18643
  description := "RUBI 4.3.3.1 #5"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):5" "4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan).m#5"

/-- integration.rubi_4_3_4_1_r1 with non-degeneracy conditions (numerically checked) -/
def rubi4341r1Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):1"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.var "A") (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19624
  description := "RUBI 4.3.4.1 #1"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):1" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#1"

/-- integration.rubi_4_3_4_1_r12 with non-degeneracy conditions (numerically checked) -/
def rubi4341r12Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r12_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 13146
  description := "RUBI 4.3.4.1 #12"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#12"

/-- integration.rubi_4_3_4_1_r13 with non-degeneracy conditions (numerically checked) -/
def rubi4341r13Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C")))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12921
  description := "RUBI 4.3.4.1 #13"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):13" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#13"

/-- integration.rubi_4_3_4_1_r14 with non-degeneracy conditions (numerically checked) -/
def rubi4341r14Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))) (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18627
  description := "RUBI 4.3.4.1 #14"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):14" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#14"

/-- integration.rubi_4_3_4_1_r15 with non-degeneracy conditions (numerically checked) -/
def rubi4341r15Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "C") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .gt (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18611
  description := "RUBI 4.3.4.1 #15"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):15" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#15"

/-- integration.rubi_4_3_4_1_r2 with non-degeneracy conditions (numerically checked) -/
def rubi4341r2Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.pow (.app2 .mul (.var "b") (.var "f")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.var "x")) (.var "m")))]
  substs := [("I1", (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.app2 .mul (.var "b") (.var "f")) (.int 0)]
  priority := 19368
  description := "RUBI 4.3.4.1 #2"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):2" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#2"

/-- integration.rubi_4_3_4_1_r3 with non-degeneracy conditions (numerically checked) -/
def rubi4341r3Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "B", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12829
  description := "RUBI 4.3.4.1 #3"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):3" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#3"

/-- integration.rubi_4_3_4_1_r4 with non-degeneracy conditions (numerically checked) -/
def rubi4341r4Nondeg : CRule where
  id := "integration.rubi_4_3_4_1_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "A", "C", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13060
  description := "RUBI 4.3.4.1 #4"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):4" "4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2).m#4"

/-- integration.rubi_4_3_4_2_r1 with non-degeneracy conditions (numerically checked) -/
def rubi4342r1Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "B")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C"))) (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 12924
  description := "RUBI 4.3.4.2 #1"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):1" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#1"

/-- integration.rubi_4_3_4_2_r14 with non-degeneracy conditions (numerically checked) -/
def rubi4342r14Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C"))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .mul (.var "B") (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "B") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "A")) (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 13149
  description := "RUBI 4.3.4.2 #14"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):14" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#14"

/-- integration.rubi_4_3_4_2_r15 with non-degeneracy conditions (numerically checked) -/
def rubi4342r15Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.app2 .add (.var "n") (.int 1))))) (.app2 .mul (.app2 .mul (.var "c") (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "n") (.int 1)))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "A") (.app2 .mul (.int (-1)) (.var "C")))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.app2 .mul (.var "C") (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 12925
  description := "RUBI 4.3.4.2 #15"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):15" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#15"

/-- integration.rubi_4_3_4_2_r2 with non-degeneracy conditions (numerically checked) -/
def rubi4342r2Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.pow (.pow (.var "b") (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0),
    .ne (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 13502
  description := "RUBI 4.3.4.2 #2"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):2" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#2"

/-- integration.rubi_4_3_4_2_r3 with non-degeneracy conditions (numerically checked) -/
def rubi4342r3Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r3_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.var "f") (.int 0)]
  priority := 19049
  description := "RUBI 4.3.4.2 #3"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):3" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#3"

/-- integration.rubi_4_3_4_2_r4 with non-degeneracy conditions (numerically checked) -/
def rubi4342r4Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r4_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "C"))) (.app2 .mul (.var "B") (.var "d")))) (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "c")) (.var "d"))) (.app2 .mul (.var "A") (.pow (.var "d") (.int 2)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "A") (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.var "a") (.var "B")) (.var "c"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "C"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d")))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 12834
  description := "RUBI 4.3.4.2 #4"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):4" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#4"

/-- integration.rubi_4_3_4_2_r6 with non-degeneracy conditions (numerically checked) -/
def rubi4342r6Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r6_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")) (.app2 .add (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.var "c") (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "B")) (.var "d")) (.app2 .add (.var "n") (.int 2))))))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "B", "C", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ge (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 18008
  description := "RUBI 4.3.4.2 #6"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):6" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#6"

/-- integration.rubi_4_3_4_2_r7 with non-degeneracy conditions (numerically checked) -/
def rubi4342r7Nondeg : CRule where
  id := "integration.rubi_4_3_4_2_r7_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "C")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "A")) (.var "d")) (.app2 .add (.var "n") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "C")))) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "C")) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "C")))) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
    .ge (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 2))) (.int 0)]
  priority := 17818
  description := "RUBI 4.3.4.2 #7"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):7" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#7"

/-- integration.rubi_4_3_9_r1 with non-degeneracy conditions (numerically checked) -/
def rubi439r1Nondeg : CRule where
  id := "integration.rubi_4_3_9_r1_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13144
  description := "RUBI 4.3.9 #1"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:1" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#1"

/-- integration.rubi_4_3_9_r10 with non-degeneracy conditions (numerically checked) -/
def rubi439r10Nondeg : CRule where
  id := "integration.rubi_4_3_9_r10_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13554
  description := "RUBI 4.3.9 #10"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:10" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#10"

/-- integration.rubi_4_3_9_r13 with non-degeneracy conditions (numerically checked) -/
def rubi439r13Nondeg : CRule where
  id := "integration.rubi_4_3_9_r13_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "x") (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.pow (.var "f") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19047
  description := "RUBI 4.3.9 #13"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:13" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#13"

/-- integration.rubi_4_3_9_r14 with non-degeneracy conditions (numerically checked) -/
def rubi439r14Nondeg : CRule where
  id := "integration.rubi_4_3_9_r14_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "x") (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.pow (.var "f") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19688
  description := "RUBI 4.3.9 #14"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:14" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#14"

/-- integration.rubi_4_3_9_r15 with non-degeneracy conditions (numerically checked) -/
def rubi439r15Nondeg : CRule where
  id := "integration.rubi_4_3_9_r15_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13747
  description := "RUBI 4.3.9 #15"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:15" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#15"

/-- integration.rubi_4_3_9_r16 with non-degeneracy conditions (numerically checked) -/
def rubi439r16Nondeg : CRule where
  id := "integration.rubi_4_3_9_r16_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13802
  description := "RUBI 4.3.9 #16"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#16"

/-- integration.rubi_4_3_9_r19 with non-degeneracy conditions (numerically checked) -/
def rubi439r19Nondeg : CRule where
  id := "integration.rubi_4_3_9_r19_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 12920
  description := "RUBI 4.3.9 #19"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:19" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#19"

/-- integration.rubi_4_3_9_r2 with non-degeneracy conditions (numerically checked) -/
def rubi439r2Nondeg : CRule where
  id := "integration.rubi_4_3_9_r2_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13601
  description := "RUBI 4.3.9 #2"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:2" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#2"

/-- integration.rubi_4_3_9_r20 with non-degeneracy conditions (numerically checked) -/
def rubi439r20Nondeg : CRule where
  id := "integration.rubi_4_3_9_r20_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int 2)))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.app2 .mul (.int 2) (.var "n")))))]
  independent := ["a", "b", "c", "d", "e", "A", "B", "n"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .ne (.app2 .mul (.pow (.int 4) (.var "n")) (.pow (.var "c") (.var "n"))) (.int 0)]
  priority := 13501
  description := "RUBI 4.3.9 #20"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:20" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#20"

/-- integration.rubi_4_3_9_r9 with non-degeneracy conditions (numerically checked) -/
def rubi439r9Nondeg : CRule where
  id := "integration.rubi_4_3_9_r9_nondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13500
  description := "RUBI 4.3.9 #9"
  provenance := migrated "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:9" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#9"

end OSR.IntegrationNum1
