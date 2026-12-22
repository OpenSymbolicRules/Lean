module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37RadicalSign

def rubi4131r40Nondeg : CRule :=
  { rubi_4_1_3_1_r40 with
    id := rubi_4_1_3_1_r40.id ++ "_nondegenerate"
    conditions := rubi_4_1_3_1_r40.conditions ++ [.gt (.var "d") (.int 0)] }

@[local simp] private theorem readTwo : intValue? (2:ℝ) = some 2 :=
  (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℝ) = some (-1) :=
  (intValue?_eq _ _).2 (by norm_num)

private theorem chart {d u : ℝ} (hd : 0 < d) (hn : √(d*u) ≠ 0) :
    0 < u ∧ √(d*u) = √d * √u := by
  have pos := (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)))
  exact ⟨pos_of_mul_pos_right pos hd.le, Real.sqrt_mul hd.le _⟩

theorem rubi4131r40Nondeg_real : rubi4131r40Nondeg.Holds .real := by
  let R := rubi4131r40Nondeg
  intro env guards t source
  have hd : 0 < env "d" := by
    have hg := guards (.gt (.var "d") (.int 0)) (by simp [rubi4131r40Nondeg])
    simpa [Cond.Holds, Defined, eval, Interp.real] using hg
  have dh := (Real.sqrt_pos.2 hd).ne'
  have near : ∀ᶠ w in 𝓝 t, (0 ≤ env "a"+env "b"*Real.sin (env "e" + env "f" * w) ∧ 0 ≤ env "d"*Real.sin (env "e" + env "f" * w)) ∧
      √(env "a"+env "b"*Real.sin (env "e" + env "f" * w)) ≠ 0 ∧ √(env "d"*Real.sin (env "e" + env "f" * w)) ≠ 0 := by
    filter_upwards [source] with w hw
    simpa [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,Defined,eval,Interp.real] using hw
  have spec : ∀ᶠ w in 𝓝 t, 0 < Real.sin (env "e" + env "f" * w) ∧ √(env "d" * Real.sin (env "e" + env "f" * w)) = √(env "d") * √(Real.sin (env "e" + env "f" * w)) := by
    filter_upwards [near] with w hw
    exact chart hd hw.2.2
  constructor
  · intro j hj
    simp only [rubi4131r40Nondeg,rubi_4_1_3_1_r40,List.mem_singleton] at hj
    subst j
    filter_upwards [near,spec] with w hw hs
    norm_num [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,Defined,eval,Interp.real,hs.1.le,Real.sqrt_ne_zero'.2 hs.1]
    tauto
  · intro Φ hp
    have der := hp R.integrals[0]! (by simp [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40])
    norm_num [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,eval,Interp.real] at der
    constructor
    · filter_upwards [near,spec] with w hw hs
      norm_num [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,Defined,eval,Interp.real,recEnv,hs.1.le]
      exact ⟨hw.1.2,dh,hs.1.ne'⟩
    · have h := der.const_mul (√(env "d"))⁻¹
      apply (h.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [spec] with w hw
        norm_num [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,eval,Interp.real,recEnv,hw.2,Real.sqrt_ne_zero'.2 hw.1]
      · norm_num [R,rubi4131r40Nondeg,rubi_4_1_3_1_r40,eval,Interp.real,spec.self_of_nhds.2]
        ring
#print axioms rubi4131r40Nondeg_real
end OSR.Lp37RadicalSign
