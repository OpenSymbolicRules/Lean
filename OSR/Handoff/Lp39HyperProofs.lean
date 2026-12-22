module

public import OSR.Handoff.Lp39HyperRules

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp39HyperRules
@[local simp] private theorem readTwo : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readMOne : intValue? (-1:ℝ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem reduce (env:String → ℝ)
    (guard:(Cond.int oddHalf).Holds Interp.real env)
    (w:ℝ) (source:Defined Interp.real (Function.update env "x" w) src) :
    let E := Function.update env "x" w
    Defined Interp.real E num ∧ Defined Interp.real E (inv den) ∧
    eval Interp.real E src = eval Interp.real E num * eval Interp.real E (inv den) := by
  simp [Cond.Holds,Defined,eval,Interp.real] at guard
  obtain ⟨k,hk⟩ := guard
  have ki := (intValue?_eq _ _).1 hk
  have kn : env "n"=2*(k:ℝ)+1 := by linarith
  have next : intValue? ((env "n"+1)*2⁻¹) = some (k+1) := (intValue?_eq _ _).2 (by rw [kn]; push_cast; ring)
  simp [Defined,eval,Interp.real] at source
  obtain ⟨lo,hi⟩ := source
  have pos : 0 < 1+env "a"*w := by linarith
  have neg : 0 < 1+ -(env "a"*w) := by linarith
  have sq : 0 < 1+ -(env "a"^2*w^2) := by nlinarith [mul_pos pos neg]
  have ns := (Real.sqrt_pos.mpr sq).ne'
  have nz := zpow_ne_zero k neg.ne'
  have value := Lp39HyperIdentity.odd_exp_artanh (env "a"*w) k lo hi
  have upper : env "a"^2*w^2 ≤ 1 := by linarith
  simp [Defined,eval,Interp.real,hk,next,pos.ne',neg.ne',upper,ns,nz]
  simpa [kn,sub_eq_add_neg,mul_pow] using value

private theorem recursive {F H:Expr} {cs:List Cond}
    (point: ∀ (env:String→ℝ), (∀ g ∈ cs, g.Holds Interp.real env) → ∀ w,
      let E := Function.update env "x" w
      Defined Interp.real E F → Defined Interp.real E H ∧ eval Interp.real E F = eval Interp.real E H) :
    AntiderivRecHolds Interp.real "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,recEnv] using slopes ("I1",H) (by simp)

theorem oddExpArtanh_real : oddExpArtanh.Holds .real := by
  apply recursive
  intro env guards w
  dsimp only
  intro source
  obtain ⟨dn,di,e⟩ := reduce env (guards _ (by simp [oddExpArtanh])) w source
  exact ⟨⟨dn,di⟩,e⟩

theorem weightedOddExpArtanh_real : weightedOddExpArtanh.Holds .real := by
  apply recursive
  intro env guards w
  dsimp only
  intro source
  obtain ⟨dw,ds⟩ := source
  obtain ⟨dn,di,e⟩ := reduce env (guards _ (by simp [weightedOddExpArtanh,oddExpArtanh])) w ds
  refine ⟨⟨⟨dw,dn⟩,di⟩,?_⟩
  change _ * eval Interp.real _ src = _ * _ * _
  rw [e,mul_assoc]
#print axioms oddExpArtanh_real
#print axioms weightedOddExpArtanh_real
end OSR.Lp39HyperRules
