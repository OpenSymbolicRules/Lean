module

public import OSR.IntegrationBounds
public import OSR.Handoff.HyperbolicRepairSolve

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.HyperbolicRepair

/-- Preserve the published recurrence and add its nonzero parameter guard. -/
def withNonzeroB (r : CRule) : CRule :=
  { r with conditions := .ne (.var "b") (.int 0) :: r.conditions }

open Lean.Parser.Tactic
set_option maxHeartbeats 1500000
local syntax "repair" term:max ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| repair $mode:term $r:ident $S:ident $C:ident $ds:ident $dc:ident $sgn:term [$defs,*]) => `(tactic|
  (intro env hc t hF
   let family : ℕ := $mode
   have G := hc
   norm_num [withNonzeroB,$defs,*,Cond.Holds,Defined,eval,Interp.real] at G
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [withNonzeroB,$defs,*,Defined,eval,Interp.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [withNonzeroB,$defs,*,Defined,eval,Interp.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [withNonzeroB,$defs,*,Defined,eval,Interp.real,hp] at h
   have em := (intValue?_eq _ _).mp hm
   have en := (intValue?_eq _ _).mp hn
   have ep := (intValue?_eq _ _).mp hp
   have hb : env "b" ≠ 0 := by tauto
   have hnpos : 0 < n := by exact_mod_cast (show (0:ℝ) < (n:ℝ) by grind)
   have hmn : n ≤ m := by
     have : (n:ℝ) < (m:ℝ)+1 := by grind
     exact Int.le_of_lt_add_one (by exact_mod_cast this)
   have hwide : family ≠ 2 → 2 * n ≤ m := by
     intro mode
     first
     | exact False.elim (mode (by decide))
     | have bound : (2:ℝ)*(n:ℝ) < (m:ℝ)+1 := by grind
       have lim : 2*n < m+1 := by exact_mod_cast bound
       omega
   have plus : family = 0 → 2 ≤ p := by
     intro mode
     first
     | omega
     | have bound : (1:ℝ) < (p:ℝ) := by grind
       have lim : (1:ℤ) < p := by exact_mod_cast bound
       omega
   have lower : family = 1 → p < -2 := by
     intro mode
     first
     | omega
     | have bound : (p:ℝ) < -1 := by grind
       have lim : p < -1 := by exact_mod_cast bound
       have nex : (p:ℝ) ≠ -2 := by grind
       have nexi : p ≠ -2 := by exact_mod_cast nex
       omega
   have nepm : env "p"+1 ≠ 0 := by
     first | (have h := plus (by decide); grind) | (have h := lower (by decide); grind) | grind
   have nzN : env "n" ≠ 0 := by grind
   have dm : ¬ m-n < 0 := by omega
   have dm1 : ¬ m-n+1 < 0 := by omega
   have dn : ¬ n < 0 := by omega
   have rd : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
   have r2 : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
   have iMN : intValue? (env "m" + -env "n") = some (m-n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iMN1 : intValue? (env "m" + -env "n"+1) = some (m-n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iM2 : intValue? (env "m" + -(2*env "n")) = some (m-2*n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have iM21 : intValue? (env "m" + -(2*env "n")+1) = some (m-2*n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have pp : intValue? (env "p"+1) = some (p+1) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pp2 : intValue? (env "p"+2) = some (p+2) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pm : intValue? (env "p"+ -1) = some (p-1) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have pm2 : intValue? (env "p"+ -2) = some (p-2) := (intValue?_eq _ _).2 (by rw [ep]; push_cast; ring)
   have hs : ∀ᶠ x in 𝓝 t, p < 0 → $S (env "a"+env "b"*x^n) ≠ 0 := by
     filter_upwards [hF] with x hx
     norm_num [withNonzeroB,$defs,*,Defined,eval,Interp.real,hm,hn,hp] at hx ⊢
     all_goals tauto
   constructor
   · intro i hi
     simp only [withNonzeroB,$defs,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     first | (rcases hi with h | h <;> subst i) | subst i
     all_goals
       filter_upwards [hs] with x hx
       try simp at hx
       norm_num [withNonzeroB,$defs,*,Defined,eval,Interp.real,hm,hn,hp,pp,pp2,pm2,iMN,iM2,dn,dm]
       all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
         (have j := hwide (by decide); grind) | grind
   intro Φ hΦ
   have P := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$defs,*])
   constructor
   · filter_upwards [hs] with x hx
     try simp at hx
     norm_num [withNonzeroB,$defs,*,recEnv,Defined,eval,Interp.real,hm,hn,hp,rd,r2,
       iMN1,iM21,pp,pp2,pm,dn,dm1,hb,nzN,nepm]
     all_goals first | (have h := plus (by decide); have j := hwide (by decide); grind) |
       (have h := lower (by decide); have j := hwide (by decide); grind) | grind
   have nR : (n:ℝ) ≠ 0 := by exact_mod_cast hnpos.ne'
   have ht := hs.self_of_nhds
   norm_num [withNonzeroB,$defs,*,eval,Interp.real,hn,hp,iMN,pp,pp2,pm2,hm] at P
   norm_num [withNonzeroB,$defs,*,recEnv,eval,Interp.real,hm,hn,hp,rd,r2,
     iMN1,iM21,pp,pp2,pm]
   simp only [em,en,ep]
   first
   | (have : family=2 := by decide
      have A := oneStep $S $C $ds (env "a") (env "b") t m n p hnpos hmn (by by_cases h : p < 0; exact Or.inl (ht h); exact Or.inr (by omega))
      have neq : (p:ℝ)+1 ≠ 0 := by simpa [ep] using nepm
      have d := eliminateOne (mul_ne_zero (mul_ne_zero hb nR) neq) A P
      convert d using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring)
   | (have sm := hwide (by decide)
      have I : ∀ z:ℝ, ($C z)^2=($S z)^2+$sgn := by
        intro z
        first | linear_combination Real.cosh_sq_sub_sinh_sq z | linear_combination -Real.cosh_sq_sub_sinh_sq z
      have Q := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$defs,*])
      norm_num [withNonzeroB,$defs,*,eval,Interp.real,hn,hp,iM2,pp2] at Q
      first
      | (have high := plus (by decide)
         have J := boundaryTerms $S $C $sgn $ds $dc I (env "a") (env "b") t m n p hnpos sm (Or.inr high)
         have pR : (p:ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
         have d := solveUpper (mul_ne_zero hb nR) pR J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring)
      | (have low := lower (by decide)
         have J := boundaryTerms $S $C $sgn $ds $dc I (env "a") (env "b") t m n (p+2) hnpos sm (Or.inl (ht (by omega)))
         simp only [show p+2-1=p+1 by omega,add_sub_cancel_right,Int.cast_add,Int.cast_ofNat] at J
         have qR : (p:ℝ)+2 ≠ 0 := by exact_mod_cast (show p+2 ≠ 0 by omega)
         have q1 : (p:ℝ)+2-1 ≠ 0 := by exact_mod_cast (show p+2-1 ≠ 0 by omega)
         have d := solveLower (mul_ne_zero hb nR) qR q1 (by norm_num : (($sgn) : ℝ)^2=1) J.1 J.2 P Q
         convert d using 1 <;> first | (funext x; simp only [mul_inv_rev,mul_pow,inv_pow]; ring) | ring))))

theorem r35_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r35).Holds .real := by
  repair 0 IntegrationBounds.rubi_6_1_12_r35 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r35, IntegrationRec122.rubi6112r35]

theorem r36_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r36).Holds .real := by
  repair 0 IntegrationBounds.rubi_6_1_12_r36 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r36, IntegrationRec122.rubi6112r36]

theorem r43_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r43).Holds .real := by
  repair 1 IntegrationBounds.rubi_6_1_12_r43 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r43, IntegrationRec122.rubi6112r43]

theorem r44_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r44).Holds .real := by
  repair 1 IntegrationBounds.rubi_6_1_12_r44 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r44, IntegrationRec122.rubi6112r44]

theorem r67_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r67).Holds .real := by
  repair 2 IntegrationBounds.rubi_6_1_12_r67 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r67, IntegrationRec122.rubi6112r67]

theorem r68_nonzeroB_real : (withNonzeroB IntegrationBounds.rubi_6_1_12_r68).Holds .real := by
  repair 2 IntegrationBounds.rubi_6_1_12_r68 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ)
    [IntegrationBounds.rubi_6_1_12_r68, IntegrationRec122.rubi6112r68]

end OSR.HyperbolicRepair
