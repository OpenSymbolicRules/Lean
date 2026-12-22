module

public import OSR.Handoff.Lp38CBase

@[expose] public section

open OSR OSR.Calculus OSR.IntegrationRec112 OSR.Lp38C Filter Topology
namespace OSR.Lp38CMatch

def ratio : Expr := mul (mul (v "c") (.pow (v "e") (v "p"))) (.pow (v "f") (.int (-1)))

/-- Principal-log equality using the existing complex vocabulary. Both arguments lie
on the negative ray precisely when the original ratio is strictly positive real. -/
def positiveReal (r : Expr) : Cond := .eq
  (add (.app1 .ln (mul (.int (-1)) r)) (.app1 .ln (mul (.int (-1)) (.pow r (.int (-1))))))
  (mul (.int 2) (.app1 .ln (.int (-1))))

theorem positiveReal_iff (r : ℂ) : Complex.log (-r) + Complex.log (-(r⁻¹)) = 2*Complex.log (-1) ↔
    ∃ y : ℝ, 0 < y ∧ r=y := by
  constructor
  · intro h
    have hi : (-r).arg + (-(r⁻¹)).arg = Real.pi + Real.pi := by
      simpa only [two_mul,Complex.add_im,Complex.log_im,Complex.arg_neg_one] using congrArg Complex.im h
    have eq : (-r).arg = Real.pi := by linarith [Complex.arg_le_pi (-r),Complex.arg_le_pi (-(r⁻¹))]
    obtain ⟨neg,real⟩ := Complex.arg_eq_pi_iff.mp eq
    refine ⟨r.re,by simpa using neg,?_⟩
    apply Complex.ext <;> simp_all
  · rintro ⟨y,hy,rfl⟩
    have logNeg (x : ℝ) (hx : 0 < x) : Complex.log (-(x:ℂ)) = (Real.log x:ℂ)+Complex.log (-1) := by
      simpa using (Complex.log_ofReal_mul (x := -1) hx (by norm_num))
    rw [← Complex.ofReal_inv,logNeg _ hy,logNeg _ (inv_pos.mpr hy),Real.log_inv,Complex.ofReal_neg]; ring

#print axioms positiveReal_iff

def matched : List Cond := [eq0 (add (v "a") (mul (v "b") (.app1 .ln ratio))),z "d",.eq (v "m") (.int (-2)),
  .eq (v "q") (mul (v "n") (v "p")), positiveReal ratio]

def logPowLogBinOverXNondegMatched := restrict logPowLogBinOverXNondeg "_matched_log_terms" matched

open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

@[local simp] private theorem readTwo : intValue? (2:ℂ)=some 2 := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem readM1 : intValue? (-1:ℂ)=some (-1) := (intValue?_eq _ _).2 (by norm_num)

theorem logPowLogBinOverXNondegMatched_complex : logPowLogBinOverXNondegMatched.Holds .complex := by
  show AntiderivRecHolds Interp.complex "x" logPowLogBinOverXNondegMatched.conditions logPowLogBinOverXNondeg.body logPowLogBinOverXNondeg.result logPowLogBinOverXNondeg.integrals
  intro env gs t source
  have guard : All env matched := extra gs
  have old : All env logPowLogBinOverXNondeg.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm] at hh
  have cm := (intValue?_eq _ _).1 hm
  rcases hq : intValue? (env "q") with _ | jq
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq] at hh
  have cq := (intValue?_eq _ _).1 hq
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn] at hh
  have cn := (intValue?_eq _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp] at hh
  have cp := (intValue?_eq _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [logPowLogBinOverXNondeg])
  simpl [Cond.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined Interp.complex (Function.update env "x" x) logPowLogBinOverXNondeg.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have g1 := old _ (show logPowLogBinOverXNondeg.conditions[1]! ∈ logPowLogBinOverXNondeg.conditions by simp [logPowLogBinOverXNondeg])
  simpl [logPowLogBinOverXNondeg,Cond.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [logPowLogBinOverXNondeg,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,nextm,nextn,recEnv,dd,g1] at hv ⊢
    all_goals grind
  · have ga := guard _ (show (matched[0]!) ∈ matched by simp [matched])
    have gd := guard _ (show (matched[1]!) ∈ matched by simp [matched])
    have gm := guard _ (show (matched[2]!) ∈ matched by simp [matched])
    have gq := guard _ (show (matched[3]!) ∈ matched by simp [matched])
    have gf := guard _ (show (matched[4]!) ∈ matched by simp [matched])
    simpl [matched,Cond.Holds,Defined,eval,Interp.complex,hp] at gd gm gq
    let ρ := env "c"*(env "e")^jp*(env "f")⁻¹
    have G : env "a"+env "b"*Complex.log ρ=0 := by
      simpl [matched,ratio,eq0,add,mul,v,Cond.Holds,Defined,eval,Interp.complex,hp,ρ] at ga ⊢
      tauto
    have positive : ∃ r : ℝ, 0 < r ∧ ρ=r := by
      apply (positiveReal_iff ρ).mp
      simpl [matched,positiveReal,ratio,eq0,add,mul,v,Cond.Holds,Defined,eval,Interp.complex,hp,ρ] at gf ⊢
      tauto
    obtain ⟨r,rpos,hr⟩ := positive
    have nf : env "f" ≠ 0 := by intro hf; simp [ρ,hf] at hr; exact (show (r:ℂ) ≠ 0 by exact_mod_cast rpos.ne') hr.symm
    have jm0 : jm = -2 := by exact_mod_cast cm.symm.trans gm
    have jq0 : jq=jn*jp := by exact_mod_cast (show (jq:ℂ) = (jn:ℂ)*(jp:ℂ) by rw [←cq,←cn,←cp,gq])
    have args (w : ℂ) : env "c"*(env "d"+env "e"*w^jn)^jp = (r:ℂ)*(env "f"*w^jq) := by
      rw [← hr,gd,zero_add,mul_zpow,← zpow_mul,jq0]; dsimp [ρ]; field_simp [nf]
    have factors (w : ℂ) (nz : w ≠ 0) : env "a"+env "b"*Complex.log (env "c"*(env "d"+env "e"*w^jn)^jp) = env "b"*Complex.log (env "f"*w^jq) := by
      rw [args,Complex.log_ofReal_mul rpos (mul_ne_zero nf (zpow_ne_zero _ nz))]
      rw [hr,← Complex.ofReal_log rpos.le] at G
      linear_combination G
    let L (w : ℂ) := Complex.log (env "f"*w^jq)
    have nz (w : ℂ) (hw : Defined Interp.complex (Function.update env "x" w) logPowLogBinOverXNondeg.body) : w ≠ 0 ∧ L w ≠ 0 := by
      simpl [logPowLogBinOverXNondeg,Defined,eval,Interp.complex,hm,hq,hn,hp,jm0,L] at hw ⊢
      tauto
    obtain ⟨nt,nL⟩ := nz t source.self_of_nhds
    have ne : env "e" ≠ 0 := by have dd := denom t source.self_of_nhds; intro ze; simp [ze,gd] at dd
    have q0 : env "q" ≠ 0 := by tauto
    let K := env "b"*env "e"
    have Kp : -1*env "b"*env "e"*env "n"*env "p"*(env "q"*(env "m"+1))⁻¹ = K := by
      dsimp [K]; rw [gm]; norm_num; rw [gq] at q0 ⊢; field_simp [left_ne_zero_of_mul q0,right_ne_zero_of_mul q0]
    have h := slopes _ (show logPowLogBinOverXNondeg.integrals[0]! ∈ logPowLogBinOverXNondeg.integrals by simp [logPowLogBinOverXNondeg])
    have H : HasDerivAt (Φ "I1") (t^(jn-1)*(L t)⁻¹*(env "e"*t^jn)⁻¹) t := by
      simpa [logPowLogBinOverXNondeg,eval,Interp.complex,hq,hn,nextm,nextn,L,jm0,gd] using h
    let C := env "b"*(env "q"*(env "m"+1))⁻¹
    apply ((H.const_mul K).const_add C).congr_deriv _ |>.congr_of_eventuallyEq
    · filter_upwards [source] with w hw
      have n := (nz w hw).2
      change eval Interp.complex (recEnv env (logPowLogBinOverXNondeg.integrals.map Prod.fst) Φ "x" w) logPowLogBinOverXNondeg.result = _
      simpl [logPowLogBinOverXNondeg,eval,Interp.complex,hq,hn,hp,nextm,recEnv,jm0,factors w (nz w hw).1]
      change (L w)⁻¹*(env "b"*L w)*((env "m"+1)⁻¹*(env "q")⁻¹) + _ = _
      rw [show (L w)⁻¹*(env "b"*L w)=env "b" by field_simp]
      dsimp [C]; simp only [mul_inv_rev] at Kp ⊢
      linear_combination Φ "I1" w * Kp
    · simpl [logPowLogBinOverXNondeg,eval,Interp.complex,hm,hq,hn,hp,factors t nt,jm0]
      change K*(t^(jn-1)*(L t)⁻¹*((t^jn)⁻¹*(env "e")⁻¹)) = ((L t)^2)⁻¹*(env "b"*L t)*t⁻¹
      rw [zpow_sub_one₀ nt]
      dsimp [K]; field_simp [nL,nt,ne,zpow_ne_zero _ nt]
#print axioms logPowLogBinOverXNondegMatched_complex
end OSR.Lp38CMatch
