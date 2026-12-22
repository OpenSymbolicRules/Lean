module

public import OSR.IntegrationRecovered

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRecovered Filter Topology
namespace OSR.Lp37ComplexTanRepair

def rubi4310r9Nondeg : CRule := { rubi_4_3_10_r9 with
  id := "integration.source_4_3_10_r9_nondegenerate"
  conditions := rubi_4_3_10_r9.conditions ++ [.ne (.var "d") (.int 0)] }

@[local simp] private theorem readTwo : intValue? (2:ℂ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readNegOne : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)

private theorem coef {a b d f R T C S : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hr : R ≠ 0) (hD : a+b*T ≠ 0) (hc : C ≠ 0) (iso : a^2+b^2=0)
    (circle : S^2+C^2=1) (tangent : T*C=S) :
    -(-(d*d*(a+b*T) + d*R*(b*(1/C^2*f))) / (d*R*(a+b*T))^2) +
      (f/(b*d))*((C^2-S^2)*R⁻¹) - (f/(a*d))*((2*S*C)*R⁻¹) = (R^2*(a+b*T))⁻¹ := by
  have cancel : (a*(C^2-S^2)-b*(2*S*C))*((a+b*T)*C)^2 = -a*b^2 := by
    rw [add_mul,mul_assoc b T C,tangent]
    grobner
  field_simp [ha,hb,hd,hr,hD,hc]
  grobner

theorem rubi4310r9Nondeg_complex : rubi4310r9Nondeg.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" rubi4310r9Nondeg.conditions rubi4310r9Nondeg.body rubi4310r9Nondeg.result rubi4310r9Nondeg.integrals
  intro env guards t source
  let a := env "a"
  let b := env "b"
  let d := env "d"
  let f := env "f"
  let R (v : ℂ) := env "c"+d*v
  let u (v : ℂ) := env "e"+f*v
  let D (v : ℂ) := a+b*Complex.tan (u v)
  have iso : a^2+b^2=0 := by
    have g := guards _ (show rubi4310r9Nondeg.conditions[0]! ∈ rubi4310r9Nondeg.conditions by simp [rubi4310r9Nondeg,rubi_4_3_10_r9])
    simpa [rubi4310r9Nondeg,rubi_4_3_10_r9,Cond.Holds,Defined,eval,Interp.complex,a,b] using g
  have hd : d ≠ 0 := by
    have g := guards _ (show rubi4310r9Nondeg.conditions[1]! ∈ rubi4310r9Nondeg.conditions by simp [rubi4310r9Nondeg,rubi_4_3_10_r9])
    simpa [rubi4310r9Nondeg,rubi_4_3_10_r9,Cond.Holds,Defined,eval,Interp.complex,d] using g
  have dom (z : ℂ) (hz : Defined Interp.complex (Function.update env "x" z) rubi4310r9Nondeg.body) :
      Complex.cos (u z) ≠ 0 ∧ R z ≠ 0 ∧ D z ≠ 0 := by
    norm_num [rubi4310r9Nondeg,rubi_4_3_10_r9,Defined,eval,Interp.complex] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2⟩
  obtain ⟨hc,hr,hD⟩ := dom t source.self_of_nhds
  have ha : a ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; simp [D,h,iso] at hD
  have hb : b ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; exact ha iso
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi4310r9Nondeg,rubi_4_3_10_r9,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      simpa [Defined,eval,Interp.complex,R,d] using (dom v hv).2.1
  · filter_upwards [source] with v hv
    obtain ⟨hC,hR,hW⟩ := dom v hv
    norm_num [rubi4310r9Nondeg,rubi_4_3_10_r9,Defined,eval,Interp.complex,recEnv]
    tauto
  · have h1 := slopes _ (show rubi4310r9Nondeg.integrals[0]! ∈ rubi4310r9Nondeg.integrals by simp [rubi4310r9Nondeg,rubi_4_3_10_r9])
    have h2 := slopes _ (show rubi4310r9Nondeg.integrals[1]! ∈ rubi4310r9Nondeg.integrals by simp [rubi4310r9Nondeg,rubi_4_3_10_r9])
    have dbl (v : ℂ) : 2*env "e"+2*env "f"*v = 2*u v := by dsimp [u,f]; ring
    norm_num [rubi4310r9Nondeg,rubi_4_3_10_r9,eval,Interp.complex,dbl] at h1 h2
    have hfun : (fun v => eval Interp.complex (recEnv env (rubi4310r9Nondeg.integrals.map Prod.fst) Φ "x" v) rubi4310r9Nondeg.result) =
        fun v => -(d*R v*D v)⁻¹ + f/(b*d)*Φ "osrIntegral1" v - f/(a*d)*Φ "osrIntegral2" v := by
      funext v
      norm_num [rubi4310r9Nondeg,rubi_4_3_10_r9,eval,Interp.complex,recEnv,R,D,u,a,b,d,f,div_eq_mul_inv]
      ring
    rw [hfun]
    have dr : HasDerivAt R d t := by simpa [R] using ((hasDerivAt_id' t).const_mul d).const_add (env "c")
    have du : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add (env "e")
    have dd := (((Complex.hasDerivAt_tan hc).comp t du).const_mul b).const_add a
    have deriv := (((((dr.const_mul d).mul dd).inv (mul_ne_zero (mul_ne_zero hd hr) hD)).neg).add (h1.const_mul (f/(b*d)))).sub (h2.const_mul (f/(a*d)))
    apply deriv.congr_deriv
    have ht : Complex.tan (u t)*Complex.cos (u t) = Complex.sin (u t) := by rw [Complex.tan_eq_sin_div_cos]; field_simp
    have alt := coef (f:=f) ha hb hd hr hD hc iso (Complex.sin_sq_add_cos_sq _) ht
    rw [Complex.cos_two_mul',Complex.sin_two_mul]
    norm_num [rubi4310r9Nondeg,rubi_4_3_10_r9,eval,Interp.complex]
    rw [mul_inv_rev] at alt
    convert alt using 1
    ring
#print axioms rubi4310r9Nondeg_complex
end OSR.Lp37ComplexTanRepair
