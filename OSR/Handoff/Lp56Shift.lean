module

public import OSR.Handoff.Lp56ShiftRules
public import OSR.Handoff.Lp47AlgebraWeighted
public import OSR.Handoff.Lp40HyperIdentities

@[expose] public section

open OSR OSR.Calculus OSR.Lp47AlgebraWeighted Filter Topology
namespace OSR.Lp56
private abbrev coeff := Expr.pow (.app2 .mul (.var "c") (.pow constantDenom (.int (-1)))) (.var "p")
@[local simp] private theorem mone : intValue? (-1:ℝ)=some (-1) := (intValue?_eq ..).2 (by norm_num)
@[local simp] private theorem two : intValue? (2:ℝ)=some 2 := (intValue?_eq ..).2 (by norm_num)

private theorem powerFactor (P D M U : ℝ) (k : ℤ)
    (fac : k=0 ∨ P=D*M*U) (dom : k<0 → P≠0) :
    (k<0 → D≠0) ∧ P^k=D^k*M^k*U^k := by
  rcases fac with rfl|e
  · simp
  · constructor
    · intro hk hd
      exact dom hk (by simp [e,hd])
    · rw [e,mul_zpow,mul_zpow]

private theorem shift_step : WeightedStep .real shiftedAtanhGuarded.conditions
    shiftedAtanhGuarded.body shiftedAtanhGuarded.integrals[0]!.2 coeff := by
  intro env gs x u src
  have he := gs shiftedAtanhGuarded.conditions[1] (List.getElem_mem ..)
  have hq := gs shiftedAtanhGuarded.conditions[3] (List.getElem_mem ..)
  have hg := gs shiftedAtanhGuarded.conditions[4] (List.getElem_mem ..)
  have hd := gs shiftedAtanhGuarded.conditions[5] (List.getElem_mem ..)
  simp [shiftedAtanhGuarded,shiftedAtanh,constantDenom,coefficientGuard,Cond.Holds,Defined,eval,Interp.real] at he hq hg hd
  obtain ⟨j,hj⟩ := hg
  simp [shiftedAtanhGuarded,shiftedAtanh,weightedEnv,Defined,eval,Interp.real] at src
  obtain ⟨⟨k,hk,hkn⟩,hz⟩ := src
  have hP := (intValue?_eq ..).1 hk
  have hN := (intValue?_eq ..).1 hj
  have plus : intValue? (env "p" + env "n"*2⁻¹) = some (k+j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;rfl)
  have minus : intValue? (env "p" + -(env "n"*2⁻¹)) = some (k-j) :=
    (intValue?_eq ..).2 (by rw [hP,hN];push_cast;ring)
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let Q := 1 + -(a^2); let P := c+d*x+e*x^2; let D := c*Q⁻¹
  let M := 1 + -a + -(b*x); let U := 1+a+b*x
  have qNZ : Q≠0 := hq
  have fac : k=0 ∨ P=D*M*U := by
    rcases hd with h|h
    · left; exact_mod_cast hP.symm.trans h
    · right
      change Q*d+2*a*b*c=0 at h
      change b^2*c+e*Q=0 at he
      change P=c*Q⁻¹*M*U
      field_simp [qNZ]
      dsimp [P,M,U]
      linear_combination x*h + x^2*he
  obtain ⟨hD,law⟩ := powerFactor P D M U k fac hkn
  have hm : M≠0 := by dsimp [M,a,b];linarith [hz.2]
  have hp : U≠0 := by dsimp [U,a,b];linarith [hz.1]
  have hU : 1+(a+b*x)=U := by dsimp [U];ring
  have hM : 1-(a+b*x)=M := by dsimp [M];ring
  have ex := Lp40HyperRules.evenExpArtanh hN hz.1 hz.2
  change Real.exp (env "n"*Real.artanh (a+b*x)) = _ at ex
  rw [hU,hM] at ex
  simp [shiftedAtanhGuarded,shiftedAtanh,constantDenom,weightedEnv,Defined,eval,Interp.real,
    hk,plus,minus,hq,show 1 + -env "a" + -(env "b"*x) ≠ 0 from hm,
    show 1+env "a"+env "b"*x ≠ 0 from hp]
  refine ⟨fun hk hc => hD hk (by simp [D,c,hc]),?_⟩
  change u*P^k*Real.exp (env "n"*Real.artanh (a+b*x))=D^k*(u*M^(k-j)*U^(k+j))
  rw [ex,law,zpow_add₀ hp,zpow_sub₀ hm,div_eq_mul_inv]
  ring

theorem shiftedAtanhGuarded_real : shiftedAtanhGuarded.Holds .real := scaled (by decide) shift_step

end OSR.Lp56
