module

public import OSR.Handoff.Lp51Elementary

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp51Elementary



set_option linter.unusedSimpArgs false
@[local simp] private theorem intM6 : intValue? (-6:ℝ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM4 : intValue? (-4:ℝ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM3 : intValue? (-3:ℝ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intM1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intZ : intValue? (0:ℝ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intO : intValue? (1:ℝ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intT : intValue? (2:ℝ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intTh : intValue? (3:ℝ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intF : intValue? (4:ℝ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem intS : intValue? (6:ℝ) = some (6) := (intValue?_eq _ _).2 (by norm_num)




set_option linter.unusedSimpArgs false
@[local simp] private theorem cintM6 : intValue? (-6:ℂ) = some (-6) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM4 : intValue? (-4:ℂ) = some (-4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM3 : intValue? (-3:ℂ) = some (-3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM2 : intValue? (-2:ℂ) = some (-2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintM1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintZ : intValue? (0:ℂ) = some (0) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintO : intValue? (1:ℂ) = some (1) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintT : intValue? (2:ℂ) = some (2) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintTh : intValue? (3:ℂ) = some (3) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintF : intValue? (4:ℂ) = some (4) := (intValue?_eq _ _).2 (by norm_num)
@[local simp] private theorem cintS : intValue? (6:ℂ) = some (6) := (intValue?_eq _ _).2 (by norm_num)



private theorem threeHalves : intValue? ((3:ℝ)/2)=none := by
  rcases h : intValue? ((3:ℝ)/2) with _ | k
  · rfl
  · have eq := (intValue?_eq _ _).1 h
    have e : (2:ℝ)*(k:ℝ)=3 := by linarith
    have i : (2:ℤ)*k=3 := by exact_mod_cast e
    omega
def AdmitsNonzero {K : Type} [NontriviallyNormedField K] (I : Interp K) (r : CRule) (env : String → K) (t : K) : Prop :=
  (∀ c ∈ r.conditions,c.Holds I env) ∧ (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) r.body) ∧
  eval I (Function.update env "x" t) r.body ≠ 0


/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4142c34_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) r4142c34.integrals[0]!.2 := by
  norm_num [r4142c34,Defined,eval,Interp.real,threeHalves,div_eq_mul_inv]
#print axioms r4142c34_residual_undefined

/-- Adding a parameter restriction cannot restore this residual on a nonempty source domain. -/
theorem r4142c34_no_applicable_repair (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4142c34.conditions++extra) r4142c34.body r4142c34.result r4142c34.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4142c34.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4142c34.body) : False :=
  r4142c34_residual_undefined env t
    (((valid env gs t hs).1 _ (show r4142c34.integrals[0]! ∈ r4142c34.integrals by simp [r4142c34])).self_of_nhds)
#print axioms r4142c34_no_applicable_repair

theorem r4142c34_real_applies : ∃ env t, AdmitsNonzero Interp.real r4142c34 env t := by
  let env : String → ℝ := fun s => if s = "e" then 0 else if s = "f" then 0 else if s = "b" then 0 else if s = "c" then 4 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4142c34,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
  · filter_upwards with z
    norm_num [r4142c34,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
  · norm_num [r4142c34,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
#print axioms r4142c34_real_applies

theorem r4142c34_refuted_real : ¬ r4142c34.Holds .real := by
  obtain ⟨env,t,gs,hs,_⟩ := r4142c34_real_applies
  intro valid
  exact r4142c34_no_applicable_repair [] valid env (by simpa using gs) t hs
#print axioms r4142c34_refuted_real

/-- The residual has a literal 3/2 exponent for every environment. -/
theorem r4512c67_residual_undefined (env:String → ℝ) (t:ℝ) :
    ¬ Defined Interp.real (Function.update env "x" t) r4512c67.integrals[0]!.2 := by
  norm_num [r4512c67,Defined,eval,Interp.real,threeHalves,div_eq_mul_inv]
#print axioms r4512c67_residual_undefined

/-- Adding a parameter restriction cannot restore this residual on a nonempty source domain. -/
theorem r4512c67_no_applicable_repair (extra : List Cond)
    (valid : AntiderivRecHolds .real "x" (r4512c67.conditions++extra) r4512c67.body r4512c67.result r4512c67.integrals)
    (env:String → ℝ) (gs : ∀ c ∈ r4512c67.conditions++extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ z in 𝓝 t,Defined .real (Function.update env "x" z) r4512c67.body) : False :=
  r4512c67_residual_undefined env t
    (((valid env gs t hs).1 _ (show r4512c67.integrals[0]! ∈ r4512c67.integrals by simp [r4512c67])).self_of_nhds)
#print axioms r4512c67_no_applicable_repair

theorem r4512c67_real_applies : ∃ env t, AdmitsNonzero Interp.real r4512c67 env t := by
  let env : String → ℝ := fun s => if s = "e" then Real.pi/2 else if s = "f" then 0 else if s = "b" then 0 else 1
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [r4512c67,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
  · filter_upwards with z
    norm_num [r4512c67,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
  · norm_num [r4512c67,env,Cond.Holds,Defined,eval,Interp.real,Fn.csc]
#print axioms r4512c67_real_applies

theorem r4512c67_refuted_real : ¬ r4512c67.Holds .real := by
  obtain ⟨env,t,gs,hs,_⟩ := r4512c67_real_applies
  intro valid
  exact r4512c67_no_applicable_repair [] valid env (by simpa using gs) t hs
#print axioms r4512c67_refuted_real

theorem r4113c9_real_empty (env:String → ℝ) (gs : ∀ c ∈ r4113c9.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) r4113c9.body) : False := by
  have g := gs _ (show r4113c9.conditions[1]! ∈ r4113c9.conditions by simp [r4113c9])
  norm_num [r4113c9,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c9,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c9_real_empty

theorem r4113c9_real : r4113c9.Holds .real := by
  intro env gs t hs
  exact (r4113c9_real_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c9_real

theorem r4113c9_complex_empty (env:String → ℂ) (gs : ∀ c ∈ r4113c9.conditions,c.Holds .complex env)
    (t:ℂ) (hs:Defined Interp.complex (Function.update env "x" t) r4113c9.body) : False := by
  have g := gs _ (show r4113c9.conditions[1]! ∈ r4113c9.conditions by simp [r4113c9])
  norm_num [r4113c9,Cond.Holds,Defined,eval,Interp.complex] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c9,Defined,eval,Interp.complex,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℂ)*((j:ℂ)-(k:ℂ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c9_complex_empty

theorem r4113c9_complex : r4113c9.Holds .complex := by
  intro env gs t hs
  exact (r4113c9_complex_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c9_complex

theorem r4113c10_real_empty (env:String → ℝ) (gs : ∀ c ∈ r4113c10.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) r4113c10.body) : False := by
  have g := gs _ (show r4113c10.conditions[1]! ∈ r4113c10.conditions by simp [r4113c10])
  norm_num [r4113c10,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c10,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c10_real_empty

theorem r4113c10_real : r4113c10.Holds .real := by
  intro env gs t hs
  exact (r4113c10_real_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c10_real

theorem r4113c11_real_empty (env:String → ℝ) (gs : ∀ c ∈ r4113c11.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) r4113c11.body) : False := by
  have g := gs _ (show r4113c11.conditions[1]! ∈ r4113c11.conditions by simp [r4113c11])
  norm_num [r4113c11,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c11,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c11_real_empty

theorem r4113c11_real : r4113c11.Holds .real := by
  intro env gs t hs
  exact (r4113c11_real_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c11_real

theorem r4113c12_real_empty (env:String → ℝ) (gs : ∀ c ∈ r4113c12.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) r4113c12.body) : False := by
  have g := gs _ (show r4113c12.conditions[1]! ∈ r4113c12.conditions by simp [r4113c12])
  norm_num [r4113c12,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c12,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c12_real_empty

theorem r4113c12_real : r4113c12.Holds .real := by
  intro env gs t hs
  exact (r4113c12_real_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c12_real

theorem r4113c13_real_empty (env:String → ℝ) (gs : ∀ c ∈ r4113c13.conditions,c.Holds .real env)
    (t:ℝ) (hs:Defined Interp.real (Function.update env "x" t) r4113c13.body) : False := by
  have g := gs _ (show r4113c13.conditions[1]! ∈ r4113c13.conditions by simp [r4113c13])
  norm_num [r4113c13,Cond.Holds,Defined,eval,Interp.real] at g
  obtain ⟨k,hk⟩ := g
  rcases h : intValue? (env "m") with _ | j
  · simp [r4113c13,Defined,eval,Interp.real,h] at hs
  have em := (intValue?_eq _ _).1 h
  have ek := (intValue?_eq _ _).1 hk
  have eq : ((2:ℤ)*(j-k):ℤ)=1 := by
    have eq : (2:ℝ)*((j:ℝ)-(k:ℝ))=1 := by linear_combination 2*ek - 2*em
    exact_mod_cast eq
  omega
#print axioms r4113c13_real_empty

theorem r4113c13_real : r4113c13.Holds .real := by
  intro env gs t hs
  exact (r4113c13_real_empty env gs t hs.self_of_nhds).elim
#print axioms r4113c13_real

end OSR.Lp51Elementary
