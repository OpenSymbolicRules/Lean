module

public import OSR.ComplexArctan

@[expose] public section

open Complex OSR

example : HasStrictDerivAt Complex.arctan (1 / (1 + (2 * I + 1) ^ 2)) (2 * I + 1) := by
  apply hasStrictDerivAt_complexArctan
  left
  simp

example : (1 + I * I) / (1 - I * I) ∉ slitPlane := by
  rw [arctan_log_mem_slitPlane_iff]
  simp

example : (1 + (-I) * I) / (1 - (-I) * I) ∉ slitPlane := by
  rw [arctan_log_mem_slitPlane_iff]
  norm_num

/-- info: 'OSR.hasStrictDerivAt_complexArctan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OSR.hasStrictDerivAt_complexArctan
/-- info: 'OSR.arctan_log_mem_slitPlane_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OSR.arctan_log_mem_slitPlane_iff

-- Both rays are excluded, including non-pole points where the value is defined.
example : ¬((1 + (2 * I) * I) / (1 - (2 * I) * I) ∈ slitPlane) := by
  rw [arctan_log_mem_slitPlane_iff]
  norm_num
example : ¬((1 + (-2 * I) * I) / (1 - (-2 * I) * I) ∈ slitPlane) := by
  rw [arctan_log_mem_slitPlane_iff]
  norm_num

-- The open segment between the poles is in the domain.
example : (1 + (I / 2) * I) / (1 - (I / 2) * I) ∈ slitPlane := by
  rw [arctan_log_mem_slitPlane_iff]
  norm_num

example {z : ℂ} (hz : z.re ≠ 0 ∨ (-1 < z.im ∧ z.im < 1)) :
    HasStrictDerivAt Complex.arctan (1 / (1 + z ^ (2 : ℤ))) z := by
  simpa using (hasStrictDerivAt_complexArctan hz)
