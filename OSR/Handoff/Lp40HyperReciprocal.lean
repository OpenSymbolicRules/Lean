module

public import OSR.Handoff.Lp40HyperBase

@[expose] public section
open OSR OSR.Calculus Filter Topology
namespace OSR.Lp40HyperRules

variable {K:Type} [NontriviallyNormedField K] (I:Interp K) (E:String → K)
private abbrev leftArg := pow (mul (.var "c") (pow (.var "x") (.var "n"))) (.int (-1))
private abbrev rightArg := mul (pow (.var "x") (mul (.int (-1)) (.var "n"))) (pow (.var "c") (.int (-1)))
private theorem inverseRel : Rel I E leftArg rightArg := by
  intro source
  have hm : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hv : I.toInt? (E "n") with _ | k
  · simp [Defined,eval,hv] at source
  have neg : I.toInt? (-(E "n"))=some (-k) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hv]; push_cast; rfl)
  simp [Defined,eval,hv,hm] at source
  have nz : 0 < k → E "x"≠0 := by
    intro pos eq; have h := source.2.2
    rw [eq,zero_zpow k pos.ne'] at h
    exact h rfl
  simp [Defined,eval,hv,hm,neg,source.2.1]
  exact nz

private theorem atanRel : Rel I E (atan leftArg) (atan rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg I.arctan eq⟩
private theorem atanhRel : Rel I E (atanh leftArg) (atanh rightArg) := by
  rintro ⟨hl,hd⟩
  obtain ⟨hr,eq⟩ := inverseRel I E hl
  exact ⟨⟨hr,eq ▸ hd⟩,congrArg (I.fn .arctanh) eq⟩

private theorem cotStmt (I:Interp K) : AntiderivRecHolds I "x" cotPower.conditions cotPower.body cotPower.result cotPower.integrals := by
  apply recursive
  intro env _ w
  exact powRel I _ _ (addRel I _ _ (mulRel I _ _ (atanRel I _)))
theorem cotPower_real : cotPower.Holds .real := cotStmt _
theorem cotPower_complex : cotPower.Holds .complex := cotStmt _

theorem cothPower_real : cothPower.Holds .real := by
  apply recursive
  intro env _ w
  exact powRel _ _ _ (addRel _ _ _ (mulRel _ _ _ (atanhRel _ _)))
theorem weightedCothPower_real : weightedCothPower.Holds .real := by
  apply recursive
  intro env _ w
  exact mulRel _ _ _ (powRel _ _ _ (addRel _ _ _ (mulRel _ _ _ (atanhRel _ _))))
#print axioms cotPower_real
#print axioms cotPower_complex
#print axioms cothPower_real
#print axioms weightedCothPower_real
end OSR.Lp40HyperRules
