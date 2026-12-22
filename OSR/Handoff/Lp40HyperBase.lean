module

public import OSR.Handoff.Lp40HyperRules

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40HyperRules
variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)

def Rel (l r:Expr) : Prop := Defined I E l → Defined I E r ∧ eval I E l = eval I E r

theorem powRel {l r:Expr} (v:Expr) (h:Rel I E l r) : Rel I E (pow l v) (pow r v) := by
  rintro ⟨hl,hd,k,hk,nz⟩
  obtain ⟨hr,eq⟩ := h hl
  refine ⟨⟨hr,hd,k,hk,eq ▸ nz⟩,?_⟩
  simp [eval,hk,eq]
theorem mulRel {l r:Expr} (v:Expr) (h:Rel I E l r) : Rel I E (mul v l) (mul v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v * ·) eq⟩
theorem addRel {l r:Expr} (v:Expr) (h:Rel I E l r) : Rel I E (add v l) (add v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v + ·) eq⟩
theorem mulChainRel {F U V:Expr} (weight:Expr) (h:Rel I E F (mul U V)) :
    Rel I E (mul weight F) (mul (mul weight U) V) := by
  rintro ⟨hw,hf⟩
  obtain ⟨⟨hu,hv⟩,eq⟩ := h hf
  refine ⟨⟨⟨hw,hu⟩,hv⟩,?_⟩
  change _ * eval I E F = (_ * _) * _
  rw [eq]; exact (mul_assoc ..).symm
theorem recursive {F H:Expr} {cs:List Cond}
    (point: ∀ (env:String→K), (∀ g ∈ cs, g.Holds I env) → ∀ w, Rel I (Function.update env "x" w) F H) :
    AntiderivRecHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,recEnv] using slopes ("I1",H) (by simp)

end OSR.Lp40HyperRules
