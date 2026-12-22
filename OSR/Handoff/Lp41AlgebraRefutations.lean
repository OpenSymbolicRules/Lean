module

public import OSR.Handoff.Lp41Algebra

@[expose] public section
open OSR OSR.Calculus OSR.Lp41Algebra Filter Topology
namespace OSR.Lp41AlgebraRefutations
variable {K : Type} [NontriviallyNormedField K]
private theorem cast5n (I : Interp K) : I.toInt? (-5:K)=some (-5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast4n (I : Interp K) : I.toInt? (-4:K)=some (-4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast3n (I : Interp K) : I.toInt? (-3:K)=some (-3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast2n (I : Interp K) : I.toInt? (-2:K)=some (-2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast1n (I : Interp K) : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast0p (I : Interp K) : I.toInt? (0:K)=some (0:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast1p (I : Interp K) : I.toInt? (1:K)=some (1:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast2p (I : Interp K) : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast3p (I : Interp K) : I.toInt? (3:K)=some (3:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast4p (I : Interp K) : I.toInt? (4:K)=some (4:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast5p (I : Interp K) : I.toInt? (5:K)=some (5:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast6p (I : Interp K) : I.toInt? (6:K)=some (6:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
private theorem cast7p (I : Interp K) : I.toInt? (7:K)=some (7:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)

variable [CharZero K]
def Failure (I : Interp K) (r : CRule) : Prop := ∃ (env : String → K) (t:K),
    (∀ g∈r.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r.body) ∧
    eval I (Function.update env "x" t) r.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r.result
private theorem r1122c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1122c3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1122c3.body) ∧
    eval I (Function.update env "x" t) r1122c3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1122c3.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [r1122c3,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [r1122c3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [r1122c3,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1122c3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1122c3_real_witness : Failure Interp.real r1122c3 :=  @r1122c3_failure ℝ _ _ Interp.real
theorem r1122c3_real : ¬ r1122c3.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1122c3_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1122c3_real
#print axioms r1122c3_real_witness
theorem r1122c3_complex_witness : Failure Interp.complex r1122c3 :=  @r1122c3_failure ℂ _ _ Interp.complex
theorem r1122c3_complex : ¬ r1122c3.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1122c3_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1122c3_complex
#print axioms r1122c3_complex_witness

private theorem r1124c2_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1124c2.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1124c2.body) ∧
    eval I (Function.update env "x" t) r1124c2.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1124c2.result := by
  let env (s:String) : K := if s="d" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [r1124c2,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [r1124c2,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [r1124c2,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1124c2,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1124c2_real_witness : Failure Interp.real r1124c2 :=  @r1124c2_failure ℝ _ _ Interp.real
theorem r1124c2_real : ¬ r1124c2.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c2_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c2_real
#print axioms r1124c2_real_witness
theorem r1124c2_complex_witness : Failure Interp.complex r1124c2 :=  @r1124c2_failure ℂ _ _ Interp.complex
theorem r1124c2_complex : ¬ r1124c2.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c2_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c2_complex
#print axioms r1124c2_complex_witness

private theorem r1124c3_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1124c3.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1124c3.body) ∧
    eval I (Function.update env "x" t) r1124c3.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1124c3.result := by
  let env (s:String) : K := if s="d" ∨ s="m" ∨ s="p" then (-1:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [r1124c3,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have v (z:K) : ContinuousAt (fun w:K => 1+-1*w^2) z := by fun_prop
    have H := (v 2).tendsto.eventually (eventually_ne_nhds (show (1+ -1*(2:K)^2)≠0 by norm_num))
    have P := (show ContinuousAt (fun w:K => 1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H,P,eventually_ne_nhds (show (2:K)≠0 by norm_num)] with z hz hp nz
    norm_num at hz hp
    norm_num [r1124c3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz,hp,nz]
  · norm_num [r1124c3,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1124c3,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1124c3_real_witness : Failure Interp.real r1124c3 :=  @r1124c3_failure ℝ _ _ Interp.real
theorem r1124c3_real : ¬ r1124c3.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c3_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c3_real
#print axioms r1124c3_real_witness
theorem r1124c3_complex_witness : Failure Interp.complex r1124c3 :=  @r1124c3_failure ℂ _ _ Interp.complex
theorem r1124c3_complex : ¬ r1124c3.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c3_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c3_complex
#print axioms r1124c3_complex_witness

private theorem r1124c22_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1124c22.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1124c22.body) ∧
    eval I (Function.update env "x" t) r1124c22.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1124c22.result := by
  let env (s:String) : K := if s="p" then (-2:K) else if s="a" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [r1124c22,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [r1124c22,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [r1124c22,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1124c22,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1124c22_real_witness : Failure Interp.real r1124c22 :=  @r1124c22_failure ℝ _ _ Interp.real
theorem r1124c22_real : ¬ r1124c22.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c22_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c22_real
#print axioms r1124c22_real_witness
theorem r1124c22_complex_witness : Failure Interp.complex r1124c22 :=  @r1124c22_failure ℂ _ _ Interp.complex
theorem r1124c22_complex : ¬ r1124c22.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1124c22_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1124c22_complex
#print axioms r1124c22_complex_witness

private theorem r1127c10_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1127c10.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1127c10.body) ∧
    eval I (Function.update env "x" t) r1127c10.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1127c10.result := by
  let env (s:String) : K := if s="a" ∨ s="p" then (-1:K) else if s="n" then (0:K) else 1
  refine ⟨env,2,?_,?_,?_,?_⟩
  · norm_num [r1127c10,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    have H := (show ContinuousAt (fun w:K => -1+w^2) 2 by fun_prop).tendsto.eventually (eventually_ne_nhds (show (-1+(2:K)^2)≠0 by norm_num))
    filter_upwards [H] with z hz
    norm_num at hz
    norm_num [r1127c10,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,hz]
  · norm_num [r1127c10,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1127c10,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1127c10_real_witness : Failure Interp.real r1127c10 :=  @r1127c10_failure ℝ _ _ Interp.real
theorem r1127c10_real : ¬ r1127c10.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1127c10_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1127c10_real
#print axioms r1127c10_real_witness
theorem r1127c10_complex_witness : Failure Interp.complex r1127c10 :=  @r1127c10_failure ℂ _ _ Interp.complex
theorem r1127c10_complex : ¬ r1127c10.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1127c10_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1127c10_complex
#print axioms r1127c10_complex_witness

private theorem r1129c6_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1129c6.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1129c6.body) ∧
    eval I (Function.update env "x" t) r1129c6.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1129c6.result := by
  let env (s:String) : K := if s="b" then (-2:K) else if s="d" then (2:K) else if s="a" ∨ s="c" ∨ s="e" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [r1129c6,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [r1129c6,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [r1129c6,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1129c6,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1129c6_real_witness : Failure Interp.real r1129c6 :=  @r1129c6_failure ℝ _ _ Interp.real
theorem r1129c6_real : ¬ r1129c6.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1129c6_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1129c6_real
#print axioms r1129c6_real_witness
theorem r1129c6_complex_witness : Failure Interp.complex r1129c6 :=  @r1129c6_failure ℂ _ _ Interp.complex
theorem r1129c6_complex : ¬ r1129c6.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1129c6_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1129c6_complex
#print axioms r1129c6_complex_witness

private theorem r1129c26_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1129c26.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1129c26.body) ∧
    eval I (Function.update env "x" t) r1129c26.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1129c26.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [r1129c26,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [r1129c26,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [r1129c26,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1129c26,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1129c26_real_witness : Failure Interp.real r1129c26 :=  @r1129c26_failure ℝ _ _ Interp.real
theorem r1129c26_real : ¬ r1129c26.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1129c26_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1129c26_real
#print axioms r1129c26_real_witness
theorem r1129c26_complex_witness : Failure Interp.complex r1129c26 :=  @r1129c26_failure ℂ _ _ Interp.complex
theorem r1129c26_complex : ¬ r1129c26.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1129c26_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1129c26_complex
#print axioms r1129c26_complex_witness

private theorem r1213c28_failure (I : Interp K) : ∃ (env : String → K) (t:K),
    (∀ g∈r1213c28.conditions, g.Holds I env) ∧
    (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) r1213c28.body) ∧
    eval I (Function.update env "x" t) r1213c28.body≠0 ∧
    ¬Defined I (Function.update env "x" t) r1213c28.result := by
  let env (s:String) : K := if s="e" ∨ s="g" ∨ s="p" then (0:K) else 1
  refine ⟨env,1,?_,?_,?_,?_⟩
  · norm_num [r1213c28,env,Cond.Holds,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  ·
    filter_upwards [eventually_ne_nhds (show (1:K)≠0 by norm_num)] with z nz
    norm_num [r1213c28,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p,nz]
  · norm_num [r1213c28,env,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
  · norm_num [r1213c28,env,Defined,eval,cast5n,cast4n,cast3n,cast2n,cast1n,cast0p,cast1p,cast2p,cast3p,cast4p,cast5p,cast6p,cast7p]
theorem r1213c28_real_witness : Failure Interp.real r1213c28 :=  @r1213c28_failure ℝ _ _ Interp.real
theorem r1213c28_real : ¬ r1213c28.Holds .real := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1213c28_real_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1213c28_real
#print axioms r1213c28_real_witness
theorem r1213c28_complex_witness : Failure Interp.complex r1213c28 :=  @r1213c28_failure ℂ _ _ Interp.complex
theorem r1213c28_complex : ¬ r1213c28.Holds .complex := by
  intro valid
  obtain ⟨env,t,guards,src,_,invalid⟩ := r1213c28_complex_witness
  exact invalid (valid env guards t src).1.self_of_nhds
#print axioms r1213c28_complex
#print axioms r1213c28_complex_witness
end OSR.Lp41AlgebraRefutations
