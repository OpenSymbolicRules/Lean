module

public import OSR.IntegrationRecovered

@[expose] public section

/-! Substitution rules over the reals. Each source neighbourhood is transported to
a neighbourhood in the residual variable before the chain rule is applied. -/

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp37Algebra

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
private theorem chain {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {cs : List Cond}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "osrIntegral1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    AntiderivSubstHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] [("osrIntegral1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "osrIntegral1" := fun e => hKI (e ▸ hn)
    simp [substEnv, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w) (.app2 .mul K (.var "osrIntegral1"))) =
          fun w => eval I env K * Φ "osrIntegral1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [substEnv, substAt]
      change HasDerivAt (fun w => eval I (substEnv I env ["osrIntegral1"] [("osrIntegral1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

def coefficient : Expr → Expr
  | .app2 .mul k _ => k
  | e => e


open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
@[local simp] private theorem intM : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intOne : intValue? (1:ℝ) = some 1 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTwo : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intFour : intValue? (4:ℝ) = some 4 := (intValue?_eq _ _).2 (by norm_num)

private theorem affineDeriv (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

private theorem quadraticDeriv (a b c t : ℝ) :
    HasDerivAt (fun x => a+b*x+c*x^2) (b+ c*(2*t)) t := by
  simpa [Pi.add_def,mul_assoc] using (affineDeriv a b t).add (((hasDerivAt_id t).pow 2).const_mul c)

private theorem openPositive {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : 0 < f t) : ∀ᶠ u in 𝓝 t, 0 < f u :=
  h.eventually (Ioi_mem_nhds p)

private theorem openNonzero {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : f t ≠ 0) : ∀ᶠ u in 𝓝 t, f u ≠ 0 :=
  h.eventually_ne p
/-- Transport through n/√q; the two polynomial identities separately check
the domain of the residual and the derivative of the transformed primitive. -/
private theorem quotientChart {Q N : ℝ → ℝ} {qn nn t p k l : ℝ}
    (dq : HasDerivAt Q qn t) (dn : HasDerivAt N nn t) (hq : 0 < Q t)
    (hl : l ≠ 0) (discr : p*Q t-(N t)^2 ≠ 0)
    (alg : k*l*(2*nn*Q t - N t*qn) = 2*(p*Q t-(N t)^2)) :
    let S := √(Q t)
    let u := N t * S⁻¹
    (∀ᶠ y in 𝓝 u, p-y^2 ≠ 0) ∧
    ∃ uv, HasDerivAt (fun x => N x*(√(Q x))⁻¹) uv t ∧
      (l*S)⁻¹ = k*(p-u^2)⁻¹*uv := by
  dsimp only
  let S := √(Q t)
  let u := N t*S⁻¹
  have sp : S ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have ss : S^2=Q t := Real.sq_sqrt hq.le
  have phi : (p-u^2)*S^2 = p*Q t-(N t)^2 := by
    dsimp [u]; rw [← ss]
    field_simp [sp]
  have nz : p-u^2≠0 := by
    intro h
    apply discr
    rw [← phi,h,zero_mul]
  refine ⟨openNonzero (f:=fun y => p-y^2) (by fun_prop) nz,_,dn.mul ((dq.sqrt hq.ne').inv sp),?_⟩
  change _ = k*(p-u^2)⁻¹*(nn*S⁻¹+N t*(-(qn/(2*S))/S^2))
  generalize hs : p-u^2 = H at nz phi ⊢
  change (l*S)⁻¹ = _
  rw [← ss] at alg
  field_simp [sp,nz,hl]
  clear * - phi alg ss sp nz hl
  grobner

theorem rubi_3_3_r5_real : IntegrationRecovered.rubi_3_3_r5.Holds .real := by
  apply chain IntegrationRecovered.rubi_3_3_r5.body (IntegrationRecovered.rubi_3_3_r5.integrals[0]!).2 (IntegrationRecovered.rubi_3_3_r5.substs[0]!).2 (coefficient IntegrationRecovered.rubi_3_3_r5.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_3_3_r5.conditions[0]! ∈ IntegrationRecovered.rubi_3_3_r5.conditions by simp [IntegrationRecovered.rubi_3_3_r5])
  have g1 := guards _ (show IntegrationRecovered.rubi_3_3_r5.conditions[1]! ∈ IntegrationRecovered.rubi_3_3_r5.conditions by simp [IntegrationRecovered.rubi_3_3_r5])
  normalise [IntegrationRecovered.rubi_3_3_r5,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : 0<c*(d+e*t) := source.1.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linarith [g1])).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := openPositive (f:=fun y => 1+c*e*y*g⁻¹) (t:=u) (by fun_prop) (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  · change (env "a"+env "b"*Real.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Real.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp
#print axioms rubi_3_3_r5_real

theorem rubi_1_1_1_2_r23_real : IntegrationRecovered.rubi_1_1_1_2_r23.Holds .real := by
  apply chain IntegrationRecovered.rubi_1_1_1_2_r23.body (IntegrationRecovered.rubi_1_1_1_2_r23.integrals[0]!).2 (IntegrationRecovered.rubi_1_1_1_2_r23.substs[0]!).2 (coefficient IntegrationRecovered.rubi_1_1_1_2_r23.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_1_1_1_2_r23.conditions[0]! ∈ IntegrationRecovered.rubi_1_1_1_2_r23.conditions by simp [IntegrationRecovered.rubi_1_1_1_2_r23])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_1_1_2_r23.conditions[1]! ∈ IntegrationRecovered.rubi_1_1_1_2_r23.conditions by simp [IntegrationRecovered.rubi_1_1_1_2_r23])
  normalise [IntegrationRecovered.rubi_1_1_1_2_r23,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let A := a+b*t
  let C := c+d*t
  let u := Real.sqrt A
  have posA : 0<A := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.self_of_nhds))
  have posC : 0<C := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have pb : 0<b := g1
  have su : u^2=A := Real.sq_sqrt posA.le
  let P (y : ℝ) := b*c + -(a*d) + d*y^2
  have rep : P u = b*C := by dsimp [P,C]; rw [su]; dsimp [A]; ring
  have p := openPositive (f:=P) (t:=u) (by dsimp [P]; fun_prop) (rep ▸ mul_pos pb posC)
  have du := (affineDeriv a b t).sqrt posA.ne'
  have sqb := (Real.sqrt_pos.mpr pb).ne'
  have squ := (Real.sqrt_pos.mpr posA).ne'
  have sqc := (Real.sqrt_pos.mpr posC).ne'
  refine ⟨?_,?_,?_,?_⟩
  · exact ⟨pb.le,sqb⟩
  · exact source.1.1
  · exact ⟨p.mono (fun _ hw => hw.le),p.mono (fun _ hw => (Real.sqrt_pos.mpr hw).ne')⟩
  · refine ⟨_,du,?_⟩
    change _ = 2*(√b)⁻¹ * (√(b*c+ -(a*d)+d*u^2))⁻¹ * (b/(2*u))
    change _ = 2*(√b)⁻¹ * (√(P u))⁻¹ * (b/(2*u))
    rw [rep,Real.sqrt_mul pb.le]
    change (√C)⁻¹*u⁻¹ = _
    field_simp [show u≠0 from squ,sqb,sqc]
    clear * - pb
    nlinarith [Real.sq_sqrt pb.le]
#print axioms rubi_1_1_1_2_r23_real

theorem rubi_1_2_1_1_r12_real : IntegrationRecovered.rubi_1_2_1_1_r12.Holds .real := by
  apply chain IntegrationRecovered.rubi_1_2_1_1_r12.body (IntegrationRecovered.rubi_1_2_1_1_r12.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_1_1_r12.substs[0]!).2 (coefficient IntegrationRecovered.rubi_1_2_1_1_r12.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_1_1_r12.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_1_1_r12.conditions by simp [IntegrationRecovered.rubi_1_2_1_1_r12])
  normalise [IntegrationRecovered.rubi_1_2_1_1_r12,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L (x:ℝ) := b+2*c*x
  let S := Real.sqrt (Q t)
  let u := L t * S⁻¹
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.self_of_nhds))
  have discr : 4*c*Q t-(L t)^2≠0 := by
    intro hz; apply g0
    dsimp [Q,L,a,b,c] at hz
    linear_combination -hz
  have dq := quadraticDeriv a b c t
  have dn := affineDeriv b (2*c) t
  have D := quotientChart (Q:=Q) (N:=L) (l:=1) (p:=4*c) (k:=2) dq dn pq one_ne_zero discr
    (by dsimp [L,Q]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,hd,?_⟩
  · exact source
  · simpa [sub_eq_add_neg, L, Q, a,b,c] using near
  · simpa [sub_eq_add_neg,L,Q,a,b,c] using eqv
#print axioms rubi_1_2_1_1_r12_real

theorem rubi_1_2_1_2_r97_real : IntegrationRecovered.rubi_1_2_1_2_r97.Holds .real := by
  apply chain IntegrationRecovered.rubi_1_2_1_2_r97.body (IntegrationRecovered.rubi_1_2_1_2_r97.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_1_2_r97.substs[0]!).2 (coefficient IntegrationRecovered.rubi_1_2_1_2_r97.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_1_2_r97.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_1_2_r97.conditions by simp [IntegrationRecovered.rubi_1_2_1_2_r97])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_1_2_r97.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_1_2_r97.conditions by simp [IntegrationRecovered.rubi_1_2_1_2_r97])
  normalise [IntegrationRecovered.rubi_1_2_1_2_r97,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L := d+e*t
  let B := b*e + -(2*c*d)
  let N (x:ℝ) := 2*a*e+ -(b*d)+B*x
  let P := 4*c*d^2-4*b*d*e+4*a*e^2
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have ln : L≠0 := source.2.1.self_of_nhds
  have discr : P*Q t-(N t)^2 = L^2*(4*a*c-b^2) := by dsimp [P,Q,N,B,L]; ring
  have dg : 4*a*c-b^2≠0 := by
    intro z; apply g0
    dsimp [a,b,c] at z
    linear_combination -z
  have dn := affineDeriv (2*a*e+ -(b*d)) B t
  have dq := quadraticDeriv a b c t
  have D := quotientChart (Q:=Q) (N:=N) (l:=L) (p:=P) (k:=-2) dq dn pq ln
    (discr ▸ mul_ne_zero (pow_ne_zero _ ln) dg) (by dsimp [P,Q,N,B,L]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,?_,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · simpa only [P,N,B,Q,a,b,c,d,e,sub_eq_add_neg] using near
  · exact hd
  · simpa only [N,B,Q,a,b,c,d,e,P,L,sub_eq_add_neg,mul_inv_rev,neg_mul] using eqv
#print axioms rubi_1_2_1_2_r97_real

theorem rubi_1_1_1_4_r28_real : IntegrationRecovered.rubi_1_1_1_4_r28.Holds .real := by
  apply chain IntegrationRecovered.rubi_1_1_1_4_r28.body (IntegrationRecovered.rubi_1_1_1_4_r28.integrals[0]!).2 (IntegrationRecovered.rubi_1_1_1_4_r28.substs[0]!).2 (coefficient IntegrationRecovered.rubi_1_1_1_4_r28.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_1_1_1_4_r28.conditions[0]! ∈ IntegrationRecovered.rubi_1_1_1_4_r28.conditions by simp [IntegrationRecovered.rubi_1_1_1_4_r28])
  normalise [IntegrationRecovered.rubi_1_1_1_4_r28,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let h := env "h"
  let A := a+b*t
  let C := c+d*t
  let E := e+f*t
  let G := g+h*t
  let U := √C
  have nzA : A≠0 := source.2.1.1.1.self_of_nhds
  have hC : 0<C := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.1.2.self_of_nhds))
  have hE : 0<E := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.1.2.self_of_nhds))
  have hG : 0<G := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have nzD : d≠0 := by dsimp [d]; tauto
  let P (u:ℝ) := b*c-a*d-b*u^2
  let Q (u:ℝ) := (d*e-c*f)*d⁻¹ + f*u^2*d⁻¹
  let R (u:ℝ) := (d*g-c*h)*d⁻¹ + h*u^2*d⁻¹
  have sq : U^2=C := Real.sq_sqrt hC.le
  have pu : P U = -d*A := by dsimp [P]; rw [sq]; dsimp [A,C]; ring
  have qu : Q U = E := by dsimp [Q]; rw [sq]; dsimp [E,C]; field_simp [nzD]; ring
  have ru : R U = G := by dsimp [R]; rw [sq]; dsimp [G,C]; field_simp [nzD]; ring
  have pn := openNonzero (f:=P) (t:=U) (by dsimp [P]; fun_prop) (pu ▸ mul_ne_zero (neg_ne_zero.mpr nzD) nzA)
  have qn := openPositive (f:=Q) (t:=U) (by dsimp [Q]; fun_prop) (qu ▸ hE)
  have rn := openPositive (f:=R) (t:=U) (by dsimp [R]; fun_prop) (ru ▸ hG)
  have du := (affineDeriv c d t).sqrt hC.ne'
  refine ⟨?_,?_,_,du,?_⟩
  · exact source.1.1.1
  · exact ⟨⟨⟨nzD,qn.mono (fun _ p => p.le)⟩,nzD,rn.mono (fun _ p => p.le)⟩,
      ⟨pn,qn.mono (fun _ p => (Real.sqrt_pos.mpr p).ne')⟩,rn.mono (fun _ p => (Real.sqrt_pos.mpr p).ne')⟩
  · change (√G)⁻¹*((√E)⁻¹*(U⁻¹*A⁻¹)) = -(2*((√(R U))⁻¹*((√(Q U))⁻¹*(P U)⁻¹))*(d/(2*U)))
    rw [pu,qu,ru]
    have nu : U ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
    field_simp [nzD,nzA,nu,(Real.sqrt_pos.mpr hE).ne',(Real.sqrt_pos.mpr hG).ne']
#print axioms rubi_1_1_1_4_r28_real

theorem rubi_1_2_2_7_r10_real : IntegrationRecovered.rubi_1_2_2_7_r10.Holds .real := by
  apply chain IntegrationRecovered.rubi_1_2_2_7_r10.body (IntegrationRecovered.rubi_1_2_2_7_r10.integrals[0]!).2 (IntegrationRecovered.rubi_1_2_2_7_r10.substs[0]!).2 (coefficient IntegrationRecovered.rubi_1_2_2_7_r10.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r10.conditions[0]! ∈ IntegrationRecovered.rubi_1_2_2_7_r10.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r10])
  have g1 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r10.conditions[1]! ∈ IntegrationRecovered.rubi_1_2_2_7_r10.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r10])
  have g2 := guards _ (show IntegrationRecovered.rubi_1_2_2_7_r10.conditions[2]! ∈ IntegrationRecovered.rubi_1_2_2_7_r10.conditions by simp [IntegrationRecovered.rubi_1_2_2_7_r10])
  normalise [IntegrationRecovered.rubi_1_2_2_7_r10,coefficient,Cond.Holds,Defined,eval,Interp.real] at g0 g1 g2 source ⊢
  let a := env "a"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let A := env "A"
  let B := env "B"
  let Q (x:ℝ) := a+c*x^4
  let S := √(Q t)
  let u := t*S⁻¹
  let D := d+e*t^2
  let P (y:ℝ) := d+2*a*e*y^2
  have pq : 0<Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have sn : S≠0 := (Real.sqrt_pos.mpr pq).ne'
  have ss : S^2=Q t := Real.sq_sqrt pq.le
  have nzD : D≠0 := source.2.1.self_of_nhds
  have nz : d≠0 := by
    intro hz; apply g0
    change env "d"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination -g1
  have nzA : a≠0 := by
    intro hz; apply g0
    change env "a"=0 at hz
    rw [hz] at g1 ⊢
    linear_combination g1
  have rel : c*d^2 = a*e^2 := by dsimp [a,c,d,e]; linear_combination g1
  have relB : B*d = -A*e := by dsimp [A,B,d,e]; linear_combination g2
  have phi : d*P u*S^2 = a*D^2 := by
    dsimp [P,u,D]; field_simp [sn]
    rw [ss]; dsimp [Q]; linear_combination t^4*rel
  have pn : P u≠0 := by intro z; rw [z,mul_zero,zero_mul] at phi; exact mul_ne_zero nzA (pow_ne_zero _ nzD) phi.symm
  have nearD := openNonzero (f:=P) (t:=u) (by dsimp [P]; fun_prop) pn
  have dq := (((hasDerivAt_id t).pow 4).const_mul c).const_add a
  have ds := dq.sqrt pq.ne'
  have du := (hasDerivAt_id t).mul (ds.inv sn)
  refine ⟨?_,?_,_,du,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · exact nearD
  · change (A+B*t^2)*(S⁻¹*D⁻¹) = A*(P u)⁻¹ * _
    generalize hy : P u = y at pn phi ⊢
    dsimp only [id] at *
    change _ = A*y⁻¹*(1*S⁻¹ + t*(-(c*(4*t^(4-1)*1)/(2*S))/S^2))
    field_simp [sn,nzD,pn]
    dsimp only [D,Q] at *
    clear * - ss rel relB phi nzD nz nzA
    grobner
#print axioms rubi_1_2_2_7_r10_real
@[local simp] private theorem complexInv : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem rubi_3_3_r5_complex : IntegrationRecovered.rubi_3_3_r5.Holds .complex := by
  apply chain IntegrationRecovered.rubi_3_3_r5.body (IntegrationRecovered.rubi_3_3_r5.integrals[0]!).2 (IntegrationRecovered.rubi_3_3_r5.substs[0]!).2 (coefficient IntegrationRecovered.rubi_3_3_r5.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show IntegrationRecovered.rubi_3_3_r5.conditions[0]! ∈ IntegrationRecovered.rubi_3_3_r5.conditions by simp [IntegrationRecovered.rubi_3_3_r5])
  have g1 := guards _ (show IntegrationRecovered.rubi_3_3_r5.conditions[1]! ∈ IntegrationRecovered.rubi_3_3_r5.conditions by simp [IntegrationRecovered.rubi_3_3_r5])
  normalise [IntegrationRecovered.rubi_3_3_r5,coefficient,Cond.Holds,Defined,eval,Interp.complex] at g0 g1 source ⊢
  let c : ℂ := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : c*(d+e*t) ≠ 0 := mul_ne_zero source.1.1 source.1.2.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linear_combination g1 - hz)).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := (show ContinuousAt (fun y : ℂ => 1+c*e*y*g⁻¹) u by fun_prop).eventually_ne (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  ·
    change (env "a"+env "b"*Complex.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Complex.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp
#print axioms rubi_3_3_r5_complex

end OSR.Lp37Algebra
