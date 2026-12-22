module

public import OSR.Handoff.Lp42Algebra
public import OSR.Handoff.Lp42SquareSubstitution
public import OSR.Handoff.Lp42OddWeight

@[expose] public section
open OSR OSR.Calculus OSR.Lp42Algebra Filter Topology
namespace OSR.Lp42AlgebraScale
abbrev scaleGuard := Cond.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1))
def r1124c11Nondeg : CRule := {r1124c11 with
  id := r1124c11.id ++ "_nondegenerate", conditions := r1124c11.conditions ++ [scaleGuard]}
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

private theorem factor (b t w : K) (j p : ℤ) (good : b≠0 ∨ j=0) (avoid : 2*j+1<0 → t≠0) :
  (2*b^j)⁻¹ * (((b*t^2)^(p+j)*w)*(2*t)) = t^(2*j+1) * (b*t^2)^p * w := by
  rcases good with b0|rfl
  · by_cases nt : t=0
    · have h : 0<2*j+1 := by
        by_contra! h
        exact avoid (by omega) nt
      rw [nt,zero_zpow _ (by omega : 2*j+1≠0)];ring
    · have bt := mul_ne_zero b0 (pow_ne_zero 2 nt)
      rw [zpow_add₀ bt, mul_zpow b (t^2) j, ←Lp42SquareSubstitution.weight j t avoid]
      field_simp [zpow_ne_zero j b0]
  · simp
    ring

private theorem valid (I : Interp K) : AntiderivSubstHolds I "x" r1124c11Nondeg.conditions r1124c11Nondeg.body r1124c11Nondeg.result r1124c11Nondeg.integrals r1124c11Nondeg.substs := by
  apply Lp42SquareSubstitution.square_subst
  · intro env Φ z
    simp [Defined,eval,substEnv]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1124c11Nondeg,r1124c11,Lp42OddWeight.lowerHalf]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    have good : env "b"≠0 ∨ j=0 := by
      have g := guards scaleGuard (by simp [r1124c11Nondeg]); simp only [Cond.Holds,Defined,eval,true_and] at g
      rcases g with h|h
      · exact Or.inl (by simpa using h)
      · right
        have one : env "m"=1 := by simpa using h
        rw [val] at one
        have h1 : 2*j+1=1 := by exact_mod_cast one
        omega
    rcases hp : I.toInt? (env "p") with _|jp
    · have H := source.self_of_nhds
      simplifyExpr [r1124c11Nondeg,r1124c11,Defined,eval,hp] at H
    rcases hq : I.toInt? (env "q") with _|jq
    · have H := source.self_of_nhds
      simplifyExpr [r1124c11Nondeg,r1124c11,Defined,eval,hq] at H
    have plus : I.toInt? (env "p"+(env "m" + -1)*(2:K)⁻¹)=some (jp+j) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 half];push_cast;rfl)
    have H := source.self_of_nhds
    simplifyExpr [r1124c11Nondeg,r1124c11,Defined,eval,hm,hp,hq,i2] at H
    have avoid : 2*j+1<0 → t≠0 := by tauto
    have nearP : ∀ᶠ u in 𝓝 (t^2), jp+j<0 → env "b"*u≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>env "b"*u) (by fun_prop)
      intro hj; by_cases h : jp<0
      · simp; tauto
      · have j0 : j<0 := by omega
        exact mul_ne_zero (good.resolve_right (by omega)) (pow_ne_zero _ (avoid (by omega)))
    have nearQ : ∀ᶠ u in 𝓝 (t^2), jq<0 → env "c"+env "d"*u≠0 := by
      apply Lp42OddWeight.stable_domain (a:=fun u:K=>env "c"+env "d"*u) (by fun_prop)
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearP,nearQ] with u hu hv
      simplifyExpr [r1124c11Nondeg,r1124c11,Defined,eval,i2,im,hp,hq,plus,half]
      simp at hu;tauto
    · rcases good with b0|rfl
      · simplifyExpr [Defined,eval,im,half,b0,zpow_ne_zero j b0]
      · simplifyExpr [Defined,eval,im,half]
    · simpa [r1124c11Nondeg,r1124c11,eval,i2,im,hp,hq,plus,hm,half] using factor (env "b") t ((env "c"+env "d"*t^2)^jq) j jp good avoid

theorem r1124c11Nondeg_real : r1124c11Nondeg.Holds .real := valid _
theorem r1124c11Nondeg_complex : r1124c11Nondeg.Holds .complex := valid _
/-- The extra guard is necessary even for pointwise definedness of the
original output; at m = 1 the interpreter allows the zero scale. -/
theorem necessary (I : Interp K) (env : String → K) (guards : ∀ g∈r1124c11.conditions, g.Holds I env)
    (ok : Defined I env r1124c11.result) : env "b"≠0 ∨ env "m"=1 := by
  obtain ⟨j,val,half⟩ := Lp42OddWeight.lower I env (guards (.int Lp42OddWeight.lowerHalf) (by simp [r1124c11,Lp42OddWeight.lowerHalf]))
  by_cases b0 : env "b"=0
  · right
    by_cases hj : j=0
    · simpa [hj] using val
    · have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
      simp [r1124c11,Defined,eval,im,half,b0,zero_zpow _ hj] at ok
  · exact Or.inl b0
#print axioms necessary
#print axioms r1124c11Nondeg_real
#print axioms r1124c11Nondeg_complex
end OSR.Lp42AlgebraScale
