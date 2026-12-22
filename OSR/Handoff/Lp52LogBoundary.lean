module

public import OSR.Handoff.Lp52LogWeights

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp52LogWeights
variable {K : Type} [NontriviallyNormedField K]

theorem necessary (I : Interp K) (sh : Bool) (env : String → K) (t : K) (Φ : String → K → K)
    (out : Defined I (recEnv env ["I1","I2"] Φ "x" t) (result sh)) : guard.Holds I env := by
  obtain ⟨_,_,k,hk,_⟩ := out.2.1.1.2
  exact ⟨by simp [Defined,signed],k,by simpa [eval,recEnv,signed] using hk⟩

private def sample (b : K) (s : String) : K :=
  if s="b" then b else if s="m" ∨ s="n" then 0 else 1

private theorem dom (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool) (b : K) :
    ∀ᶠ z in 𝓝 (1:K), Defined I (Function.update (sample b) "x" z) (body sh) := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  filter_upwards with z
  have hfn := fn sh
  cases sh <;> simp_all [Defined,eval,sample]

private theorem fails [CharZero K] (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool) :
    ¬ AntiderivRecHolds I "x" [] (body sh) (result sh) ints := by
  intro valid
  let env := sample (1/2:K)
  obtain ⟨hs,out⟩ := valid env (by simp) 1 (dom I ok fn sh _)
  let Φ (name : String) (z : K) := eval I (Function.update env "x" 1) (if name="I1" then residual true else residual false) * z
  have slopes : ∀ i∈ints, HasDerivAt (Φ i.1) (eval I (Function.update env "x" 1) i.2) 1 := by
    intro i hi
    simp only [ints,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simpa [Φ] using (hasDerivAt_id (1:K)).const_mul _
  have g := necessary I sh env 1 Φ (out Φ slopes).1.self_of_nhds
  obtain ⟨_,k,hk⟩ := g
  have e := (I.toInt?_eq ..).1 hk
  simp [env,eval,sample,signed] at e
  have two : (1:K)=((2*k:ℤ):K) := by push_cast;linear_combination 2*e
  have falseInt : (1:ℤ)=2*k := by exact_mod_cast two
  omega

private theorem active (I : Interp K) (ok : I.lnDefined 1 ∧ I.ln 1=0)
    (fn : ∀ sh : Bool, I.fnDefined (if sh then .sinh else .cosh) 1) (sh : Bool)
    (nz : I.fn (if sh then .sinh else .cosh) 1 ≠ 0) :
    ∃ env, (∀ g∈(fixRule sh).conditions,g.Holds I env) ∧
       (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (body sh)) ∧ eval I env (body sh) ≠ 0 := by
  have zero : I.toInt? (0:K)=some 0 := by simpa using I.toInt?_cast 0
  have one : I.toInt? (1:K)=some 1 := by simpa using I.toInt?_cast 1
  refine ⟨sample 1,?_,dom I ok fn sh 1,?_⟩
  · simp [fixRule,Cond.Holds,sample,Defined,eval,signed,one]
  · cases sh <;> simpa [sample,eval,zero,one,ok.2] using nz

private theorem fr (s : Bool) : Interp.real.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial
private theorem fc (s : Bool) : Interp.complex.fnDefined (if s then .sinh else .cosh) 1 := by cases s <;> trivial
theorem sinh_fail_real : ¬ sinhRule.Holds .real := fails .real (by norm_num [Interp.real]) fr true
theorem cosh_fail_real : ¬ coshRule.Holds .real := fails .real (by norm_num [Interp.real]) fr false
theorem sinh_fail_complex : ¬ sinhRule.Holds .complex := fails .complex (by simp [Interp.complex]) fc true
theorem cosh_fail_complex : ¬ coshRule.Holds .complex := fails .complex (by simp [Interp.complex]) fc false

abbrev ActiveAtOne (I : Interp K) (s : Bool) := ∃ env, (∀ g∈(fixRule s).conditions,g.Holds I env) ∧
  (∀ᶠ z in 𝓝 (1:K), Defined I (Function.update env "x" z) (body s)) ∧ eval I env (body s)≠0

theorem active_real (s : Bool) : ActiveAtOne .real s := @active ℝ _ .real (by norm_num [Interp.real]) fr s (by
  cases s
  · exact (Real.cosh_pos 1).ne'
  · exact (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')
theorem active_complex (s : Bool) : ActiveAtOne .complex s := @active ℂ _ .complex (by simp [Interp.complex]) fc s (by
  cases s
  · change Complex.cosh 1≠0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_cosh, ne_eq, Complex.ofReal_eq_zero] using (Real.cosh_pos 1).ne'
  · change Complex.sinh 1 ≠ 0
    simpa only [← Complex.ofReal_one,← Complex.ofReal_sinh, ne_eq, Complex.ofReal_eq_zero] using
      (Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1)).ne')
end OSR.Lp52LogWeights
