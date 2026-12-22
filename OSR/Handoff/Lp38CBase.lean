module

public import OSR.IntegrationRec111
public import OSR.IntegrationRec112
public import OSR.IntegrationRec114

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp38C

abbrev v (s : String) : Expr := .var s
abbrev add (a b : Expr) : Expr := .app2 .add a b
abbrev mul (a b : Expr) : Expr := .app2 .mul a b
abbrev z (s : String) : Cond := .eq (v s) (.int 0)
abbrev eq0 (e : Expr) : Cond := .eq e (.int 0)

/-- Compile a disjunction of two sets of required conditions into ordinary OSR conditions. -/
def either (p q : List Cond) : List Cond := p.flatMap fun a => q.map (.or a)

def All (env : String → ℂ) (cs : List Cond) : Prop := ∀ c ∈ cs, c.Holds Interp.complex env

theorem either_iff {p q : List Cond} {env : String → ℂ} : All env (either p q) ↔ All env p ∨ All env q := by
  constructor
  · intro h
    by_cases hp : All env p
    · exact Or.inl hp
    · right
      simp only [All,not_forall] at hp
      obtain ⟨a,ha,na⟩ := hp
      intro b hb
      exact (h (.or a b) (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)).resolve_left na
  · intro ok c hc
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    rcases ok with hp|hq
    · exact Or.inl (hp a ha)
    · exact Or.inr (hq b hb)

abbrev constFactor (u : Expr) (p : String) : Cond :=
  eq0 (add (v "a") (mul (v "b") (.app1 .ln (mul (v "c") (.pow u (v p))))))
def zeroAffine : List Cond := either [z "a",z "b"] [z "e",constFactor (v "d") "n"]
def zeroBinomial : List Cond := either [z "a",z "b"] [.or (z "e") (z "n"),constFactor (add (v "d") (v "e")) "p"]
def flatQuadratic : List Cond := either [z "e"] [eq0 (mul (v "b") (v "g")),eq0 (add (mul (v "b") (v "f")) (mul (v "a") (v "g")))]
def flatWeighted : List Cond := [.or (z "e") (z "b")]
def flatMixed : List Cond := either zeroAffine (either [z "m",.eq (v "f") (.int 1)] [z "m",.or (z "e") (z "b")])

def restrict (r : CRule) (suffix : String) (cs : List Cond) : CRule :=
  {r with id := r.id ++ suffix, conditions := r.conditions ++ cs}

theorem extra {r : CRule} {suffix : String} {cs : List Cond} {env : String → ℂ}
    (guards : All env (restrict r suffix cs).conditions) : All env cs :=
  fun c hc => guards c (List.mem_append_right _ hc)

theorem prim (d u a : ℂ) (k : ℤ) (hd : d ≠ 0) (hk : (k:ℂ)+1 ≠ 0) (base : d*u ≠ 0 ∨ 0 ≤ k+1) :
    HasDerivAt (fun z : ℂ => (d*z)^(k+1)*a*(d*((k:ℂ)+1))⁻¹) ((d*u)^k*a) u := by
  have h := (((hasDerivAt_zpow (k+1) _ base).comp u ((hasDerivAt_id' u).const_mul d)).mul_const a).mul_const (d*((k:ℂ)+1))⁻¹
  apply h.congr_deriv
  simp only [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_one]
  field_simp
end OSR.Lp38C
