module

public import OSR.Handoff.TrigPowerShift

@[expose] public section

open Lean.Parser.Tactic
/-- Common normalization steps, including rules whose casts are already in normal form. -/
macro "nextCast" : tactic => `(tactic| first | ring1 | (push_cast; ring1))
macro "nextBound" h:term : tactic => `(tactic|
  first | exact_mod_cast $h | (obtain hlt | heq := $h; exact_mod_cast le_of_lt hlt; exact_mod_cast le_of_eq heq.symm))
macro "nextNorm" loc:location : tactic => `(tactic| try norm_num [] $loc)
macro "nextSub" loc:location : tactic => `(tactic| try simp only [sub_eq_add_neg] $loc)
macro "nextTrig" loc:location : tactic => `(tactic|
  simp only [OSR.Fn.csc, OSR.Fn.sec, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, one_div, div_eq_mul_inv] $loc)
macro "nextDom" : tactic => `(tactic|
  first | omega | (simp only [ne_eq, mul_eq_zero, not_or]; grind -ring (splits := 5)))
