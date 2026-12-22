module

public import OSR.Handoff.Trig4142Primitive
public import OSR.Handoff.TrigComplexPrimitive
public import OSR.IntegrationNum1.Sine

@[expose] public section

namespace OSR.TrigCandidates
open OSR OSR.Calculus OSR.IntegrationNum1 Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi4131r9Nondeg_real : rubi4131r9Nondeg.Holds .real := by
  change AntiderivHoldsUnder Interp.real "x" rubi4131r9Nondeg.conditions rubi4131r9Nondeg.body rubi4131r9Nondeg.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4131r9Nondeg, Interp.real, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4131r9Nondeg, Interp.real, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi4131r9Nondeg.conditions[0]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi4131r9Nondeg.conditions[1]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi4131r9Nondeg.conditions[2]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi4131r9Nondeg.conditions[3]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rubi4131r9Nondeg.conditions[4]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rubi4131r9Nondeg.conditions[5]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi4131r9Nondeg, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Real.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℝ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℝ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℝ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℝ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rubi4131r9Nondeg, Defined, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval Interp.real (Function.update env "x" w) rubi4131r9Nondeg.result) =
        fun w => k * (Real.cos (env "e"+env "f"*w) * (env "a"+env "b"*Real.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Real.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rubi4131r9Nondeg, eval, Interp.real, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((Trig4142.primitive hU hV).const_mul k).congr_deriv
    norm_num [rubi4131r9Nondeg, eval, Interp.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [Trig4142.cosineWeight m ha hb]
    simp only [show Real.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

set_option maxHeartbeats 1000000 in
theorem rubi4131r9Nondeg_complex : rubi4131r9Nondeg.Holds .complex := by
  change AntiderivHoldsUnder Interp.complex "x" rubi4131r9Nondeg.conditions rubi4131r9Nondeg.body rubi4131r9Nondeg.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi4131r9Nondeg, Interp.complex, Defined, eval, hm] at h
  have em := (intValue?_eq _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi4131r9Nondeg, Interp.complex, Defined, eval, hn] at h
  have en := (intValue?_eq _ _).mp hn
  have idx0 : intValue? ((((n:ℂ) + 1) + -1) : ℂ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx1 : intValue? (((m:ℂ) + -1) : ℂ) = some (m - 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx2 : intValue? (((n:ℂ) + 1) : ℂ) = some (n + 1) :=
    (intValue?_eq _ _).mpr (by push_cast; ring1)
  have idx3 : intValue? ((-1 + -1) : ℂ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx4 : intValue? ((2 + -1) : ℂ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx5 : intValue? ((m:ℂ) : ℂ) = some (m) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx6 : intValue? ((n:ℂ) : ℂ) = some (n) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx7 : intValue? (-1 : ℂ) = some (-1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx8 : intValue? (-2 : ℂ) = some (-2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx9 : intValue? (0 : ℂ) = some (0) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx10 : intValue? (1 : ℂ) = some (1) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx11 : intValue? (2 : ℂ) = some (2) :=
    (intValue?_eq _ _).mpr (by ring1)
  have idx12 : intValue? (3 : ℂ) = some (3) :=
    (intValue?_eq _ _).mpr (by ring1)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12
  have guard0 := hcs (rubi4131r9Nondeg.conditions[0]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard0
  have guard1 := hcs (rubi4131r9Nondeg.conditions[1]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard1
  have guard2 := hcs (rubi4131r9Nondeg.conditions[2]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard2
  have guard3 := hcs (rubi4131r9Nondeg.conditions[3]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard3
  have guard4 := hcs (rubi4131r9Nondeg.conditions[4]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard4
  have guard5 := hcs (rubi4131r9Nondeg.conditions[5]!) (by simp [rubi4131r9Nondeg])
  norm_num [rubi4131r9Nondeg, Cond.Holds, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi4131r9Nondeg, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at h0
  repeat' casesm* _ ∧ _
  let S := Complex.sin (env "e"+env "f"*t)
  let k := (env "B"*env "c"-env "A"*env "d") *
    (env "f"*((n:ℂ)+1)*((env "c")^2-(env "d")^2))⁻¹
  have hU : m<0 → env "a"+env "b"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hV : n<0 → env "c"+env "d"*Complex.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have ha : (env "a")^2-(env "b")^2=0 := by linear_combination guard1
  have hb : env "b" ≠ 0 := by
    intro hz
    have hza : env "a" = 0 := by simpa [hz] using ha
    simp [hz,hza] at guard0
  have coeff : (((n:ℂ)+1)*((env "c")^2-(env "d")^2))*(env "b")*(env "A"+env "B"*S) -
      (env "B"*env "c"-env "A"*env "d") *
        ((-S)*(env "b")*(env "c"+env "d"*S)+(m:ℂ)*(env "a"-env "b"*S)*(env "c"+env "d"*S)+
          env "b"*env "d"*((n:ℂ)+1)*(1-S^2)) = 0 := by
    linear_combination (env "c"+env "d"*S)*guard4 +
      S*(env "b")*(env "B"*env "c"-env "A"*env "d")*(env "c"+env "d"*S)*guard3
  refine ⟨?_,?_⟩
  · filter_upwards [hF] with w hw
    norm_num [rubi4131r9Nondeg, Defined, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12] at hw ⊢
    grind -ring
  · have hfun : (fun w => eval Interp.complex (Function.update env "x" w) rubi4131r9Nondeg.result) =
        fun w => k * (Complex.cos (env "e"+env "f"*w) * (env "a"+env "b"*Complex.sin (env "e"+env "f"*w))^m *
          (env "c"+env "d"*Complex.sin (env "e"+env "f"*w))^(n+1)) := by
      funext w
      norm_num [rubi4131r9Nondeg, eval, Interp.complex, k, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
      simp only [sub_eq_add_neg]
      ring
    rw [hfun]
    apply ((TrigComplexPrimitive.primitive hU hV).const_mul k).congr_deriv
    norm_num [rubi4131r9Nondeg, eval, Interp.complex, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12]
    rw [TrigComplexPrimitive.cosineWeight m ha hb]
    simp only [show Complex.sin (env "e"+env "f"*t) = S from rfl]
    generalize (env "a"+env "b"*S)^m = P
    generalize (env "c"+env "d"*S)^n = Q
    dsimp only [k]
    simp only [sub_eq_add_neg, mul_inv_rev] at *
    field_simp [*]
    linear_combination -P*Q*coeff

end OSR.TrigCandidates

