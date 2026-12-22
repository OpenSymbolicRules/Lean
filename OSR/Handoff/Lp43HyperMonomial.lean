module

public import OSR.Handoff.Lp43HyperKernels
public import OSR.Handoff.Lp43HyperRules

@[expose] public section
open OSR OSR.Calculus OSR.Lp43HyperKernels Filter Topology
namespace OSR.Lp43HyperRules
@[local simp] private theorem i2 : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem iN : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem cotMonomialParts_real : cotMonomialParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cotMonomialParts.conditions cotMonomialParts.body cotMonomialParts.result cotMonomialParts.integrals
  intro env _ t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cotMonomialParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cotMonomialParts.body) :
      (n<0 → t≠0) ∧ 1 + (env "a")^2 + (2*env "a"*env "b"*t^n) + ((env "b")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt
      (fun z => Real.arctan (env "a"+env "b"*z^n)⁻¹)
        (-(env "b"*((n:ℝ)*t^(n-1))) / (1 + (env "a" + env "b" * t^n)^2)) t := by
    norm_num [cotMonomialParts,Defined,eval,Interp.real,hn] at h
    have dn : n<0 → t≠0 := by tauto
    have u : HasDerivAt (fun z => env "a"+env "b"*z^n) (env "b"*((n:ℝ)*t^(n-1))) t :=
      (((hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul (env "b")).const_add (env "a"))
    have nz : env "a"+env "b"*t^n ≠ 0 := by tauto
    refine ⟨dn,?_,cot_deriv u nz⟩
    rw [show 1+(env "a")^2+2*env "a"*env "b"*t^n + (env "b")^2*(t^n)^2 =
       1 + (env "a" + env "b" * t^n)^2 by ring]
    positivity
  obtain ⟨dom,nz,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cotMonomialParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cotMonomialParts,Defined,eval,Interp.real,hn,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cotMonomialParts,Defined,eval,recEnv,Interp.real,hn,h2] at h ⊢
    tauto
  · have s := slopes (cotMonomialParts.integrals[0]!) (by simp [cotMonomialParts])
    norm_num [cotMonomialParts,Defined,eval,recEnv,Interp.real,hn,h2,sq_power] at s ⊢
    apply (((hasDerivAt_id t).mul ang).add (s.const_mul (env "b"*env "n"))).congr_deriv
    simp only [id_eq,one_mul]
    rw [en]
    have eq : 1 + (env "a")^2 + (2*env "a"*env "b"*t^n) + ((env "b")^2*(t^n)^2) = 1 + (env "a" + env "b" * t^n)^2 := by ring
    rw [eq,div_eq_mul_inv]
    linear_combination -(env "b") * (1+(env "a"+env "b"*t^n)^2)⁻¹ * (power_slope t n dom)
#print axioms cotMonomialParts_real

theorem cothMonomialParts_real : cothMonomialParts.Holds .real := by
  change AntiderivRecHolds Interp.real "x" cothMonomialParts.conditions cothMonomialParts.body cothMonomialParts.result cothMonomialParts.integrals
  intro env _ t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [cothMonomialParts,Defined,eval,Interp.real,hn] at hs
  have en := (intValue?_eq _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined Interp.real (Function.update env "x" t) cothMonomialParts.body) :
      (n<0 → t≠0) ∧ 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt
      (fun z => Real.artanh (env "a"+env "b"*z^n)⁻¹)
        ((env "b"*((n:ℝ)*t^(n-1))) / (1 - (env "a" + env "b" * t^n)^2)) t := by
    norm_num [cothMonomialParts,Defined,eval,Interp.real,hn] at h
    have dn : n<0 → t≠0 := by tauto
    have u : HasDerivAt (fun z => env "a"+env "b"*z^n) (env "b"*((n:ℝ)*t^(n-1))) t :=
      (((hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul (env "b")).const_add (env "a"))
    have nz : env "a"+env "b"*t^n ≠ 0 := by tauto
    obtain ⟨nzD,dd⟩ := coth_deriv u nz (by tauto) (by tauto)
    refine ⟨dn,?_,dd⟩
    convert nzD using 1; ring
  obtain ⟨dom,nz,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [cothMonomialParts,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [cothMonomialParts,Defined,eval,Interp.real,hn,h2,sq_power] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [cothMonomialParts,Defined,eval,recEnv,Interp.real,hn,h2] at h ⊢
    tauto
  · have s := slopes (cothMonomialParts.integrals[0]!) (by simp [cothMonomialParts])
    norm_num [cothMonomialParts,Defined,eval,recEnv,Interp.real,hn,h2,sq_power] at s ⊢
    apply (((hasDerivAt_id t).mul ang).add (s.const_mul (env "b"*env "n")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en]
    have eq : 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) = 1 - (env "a" + env "b" * t^n)^2 := by ring
    rw [eq,div_eq_mul_inv]
    linear_combination (env "b") * (1-(env "a"+env "b"*t^n)^2)⁻¹ * (power_slope t n dom)
#print axioms cothMonomialParts_real
end OSR.Lp43HyperRules
