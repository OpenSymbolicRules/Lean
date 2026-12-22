module

public import OSR.IntegrationBounds
public import OSR.Handoff.BoundsHyperbolicDeriv

@[expose] public section

open OSR OSR.Calculus Filter Topology
namespace OSR.BoundsHyperbolic

open Lean.Parser.Tactic
set_option maxHeartbeats 1300000
local syntax "descending" ident ident ident ident ident term:max simpArgs : tactic
macro_rules
| `(tactic| descending $r:ident $s:ident $c:ident $ds:ident $dc:ident $sgn:term [$rules,*]) => `(tactic|
  (intro env hc t hF
   have gp := hc _ (show ($r).conditions[2]! ∈ ($r).conditions by simp [$rules,*])
   have gn := hc _ (show ($r).conditions[3]! ∈ ($r).conditions by simp [$rules,*])
   have gb := hc _ (show ($r).conditions[4]! ∈ ($r).conditions by simp [$rules,*])
   have gd := hc _ (show ($r).conditions[5]! ∈ ($r).conditions by simp [$rules,*])
   norm_num [$rules,*, Cond.Holds, Defined, eval, Interp.real] at gp gn gb gd
   rcases hm : intValue? (env "m") with _ | m
   · have h := hF.self_of_nhds
     norm_num [$rules,*,Defined,eval,Interp.real,hm] at h
   rcases hn : intValue? (env "n") with _ | n
   · have h := hF.self_of_nhds
     norm_num [$rules,*,Defined,eval,Interp.real,hn] at h
   rcases hp : intValue? (env "p") with _ | p
   · have h := hF.self_of_nhds
     norm_num [$rules,*,Defined,eval,Interp.real,hp] at h
   have em := (intValue?_eq _ _).mp hm
   have en := (intValue?_eq _ _).mp hn
   have ep := (intValue?_eq _ _).mp hp
   have plen : (1:ℤ) < p := by exact_mod_cast (show (1:ℝ) < (p:ℝ) by linarith)
   let k := (p-2).toNat
   have pk : p = (k:ℤ)+2 := by dsimp [k]; omega
   have npos : (0:ℤ)<n := by exact_mod_cast (show (0:ℝ)<(n:ℝ) by linarith)
   have msmall : (m:ℝ)< -1 := by
     have : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show (1:ℤ)≤n by omega)
     linarith
   have dm : (m:ℝ)+1≠0 := by linarith
   have dmn : (m:ℝ)+(n:ℝ)+1≠0 := by simpa [em,en] using gd
   have mneg : m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
   have ht := hF.self_of_nhds
   norm_num [$rules,*,Defined,eval,Interp.real,hm,hn,hp,mneg] at ht
   have tz : t ≠ 0 := by tauto
   have nt : ∀ᶠ x in 𝓝 t, x ≠ 0 := continuousAt_id.eventually_ne tz
   have pcast : env "p" = (k:ℝ)+2 := by rw [ep,pk]; push_cast; rfl
   have minus : intValue? (-1:ℝ) = some (-1) := (intValue?_eq _ _).2 (by norm_num)
   have two : intValue? (2:ℝ) = some 2 := (intValue?_eq _ _).2 (by norm_num)
   have m1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq _ _).2 (by rw [em]; push_cast; ring)
   have mn1 : intValue? (env "m"+env "n"+1)=some (m+n+1) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have m2n : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq _ _).2 (by rw [em,en]; push_cast; ring)
   have p1 : intValue? (env "p"+ -1)=some ((k:ℤ)+1) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have p2 : intValue? (env "p"+ -2)=some (k:ℤ) := (intValue?_eq _ _).2 (by rw [pcast]; push_cast; ring)
   have j0 : ¬ (k:ℤ)<0 := by omega
   have j1 : ¬ (k:ℤ)+1<0 := by omega
   have j2 : ¬ p<0 := by omega
   have ed : env "m"+1≠0 := by rwa [em]
   have edn : env "m"+env "n"+1≠0 := by rwa [em,en]
   constructor
   · intro i hi
     simp only [$rules,*,List.mem_cons,List.not_mem_nil,or_false] at hi
     rcases hi with h | h <;> subst i <;> filter_upwards [nt] with x nx <;>
       norm_num [$rules,*,Defined,eval,Interp.real,hm,hn,hp,m2n,p2,j0,j2,nx]
   intro Φ hΦ
   have h1 := hΦ _ (show ($r).integrals[0]! ∈ ($r).integrals by simp [$rules,*])
   have h2 := hΦ _ (show ($r).integrals[1]! ∈ ($r).integrals by simp [$rules,*])
   constructor
   · filter_upwards [nt] with x nx
     norm_num [$rules,*,recEnv,Defined,eval,Interp.real,hm,hn,hp,m1,mn1,p1,minus,two,j1,j2,ed,edn,nx]
   have nat2 (z:ℝ) : z^p=z^(k+2) := by rw [pk]; exact zpow_natCast z (k+2)
   have nat1 (z:ℝ) : z^((k:ℤ)+1)=z^(k+1) := zpow_natCast z (k+1)
   norm_num [$rules,*,eval,Interp.real,hp,hn,m2n,p2,nat2] at h1 h2
   have ident : ∀ w:ℝ, ($c w)^2=($s w)^2+$sgn := by
     intro w
     first | linear_combination Real.cosh_sq_sub_sinh_sq w | linear_combination -Real.cosh_sq_sub_sinh_sq w
   have D := descendingDeriv $s $c $sgn $ds $dc ident (env "a") (env "b") t m n k tz dm dmn _ _ h1 h2
   norm_num [$rules,*,eval,Interp.real,recEnv,hm,hn,hp,m1,mn1,p1,minus,two,nat1,nat2]
   simp only [em,en,pcast] 
   convert D using 1 <;> first | (funext x; simp only [mul_inv_rev]; ring) | ring))

theorem r37_real : IntegrationBounds.rubi_6_1_12_r37.Holds .real := by
  descending IntegrationBounds.rubi_6_1_12_r37 Real.sinh Real.cosh Real.hasDerivAt_sinh Real.hasDerivAt_cosh (1:ℝ) [IntegrationBounds.rubi_6_1_12_r37, IntegrationRec122.rubi6112r37]

theorem r38_real : IntegrationBounds.rubi_6_1_12_r38.Holds .real := by
  descending IntegrationBounds.rubi_6_1_12_r38 Real.cosh Real.sinh Real.hasDerivAt_cosh Real.hasDerivAt_sinh (-1:ℝ) [IntegrationBounds.rubi_6_1_12_r38, IntegrationRec122.rubi6112r38]

end OSR.BoundsHyperbolic
