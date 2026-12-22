module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37ComplexCotRepair

def rubi4312r6Nondeg : CRule := { rubi_4_3_12_r6 with
  id := "integration.source_4_3_12_r6_nondegenerate"
  conditions := rubi_4_3_12_r6.conditions ++ [.eq (.var "e") (.int 0)] }

@[local simp] private theorem readTwo : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi4312r6Nondeg_complex : rubi4312r6Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4312r6Nondeg.conditions rubi4312r6Nondeg.body rubi4312r6Nondeg.result rubi4312r6Nondeg.integrals
  intro env guards t source
  have he := guards _ (show rubi4312r6Nondeg.conditions[1]! ∈ rubi4312r6Nondeg.conditions by simp [rubi4312r6Nondeg,rubi_4_3_12_r6])
  norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,Cond.Holds,Defined,eval,Interp.complex] at he
  have g := guards _ (show rubi4312r6Nondeg.conditions[0]! ∈ rubi4312r6Nondeg.conditions by simp [rubi4312r6Nondeg,rubi_4_3_12_r6])
  norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,Cond.Holds,Defined,eval,Interp.complex,he] at g
  have hc : env "c" ≠ 0 := by intro h; simp [h] at g
  have coef : 2*env "c"*env "d"*((env "c")⁻¹*(1/2)) = env "d" := by field_simp [hc]
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi4312r6Nondeg,rubi_4_3_12_r6,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    simpa [rubi4312r6Nondeg,rubi_4_3_12_r6,Defined,eval,Interp.complex] using hv
  · filter_upwards [source] with v hv
    norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,Defined,eval,Interp.complex] at hv
    norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,Defined,eval,Interp.complex,recEnv,hc,hv]
  · have h := slopes _ (show rubi4312r6Nondeg.integrals[0]! ∈ rubi4312r6Nondeg.integrals by simp [rubi4312r6Nondeg,rubi_4_3_12_r6])
    norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,eval,Interp.complex] at h
    norm_num [rubi4312r6Nondeg,rubi_4_3_12_r6,eval,Interp.complex,recEnv,he,coef]
    exact h.const_mul _
#print axioms rubi4312r6Nondeg_complex
end OSR.Lp37ComplexCotRepair
