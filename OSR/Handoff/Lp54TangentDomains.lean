module

public import OSR.Handoff.Lp54TangentRules

@[expose] public section

open OSR OSR.Calculus
namespace OSR.Lp54Tangent
private def nonproportional : Cond := .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0))
private def isotropic : Cond := .eq (.app2 .add (.pow (.var "a") (.int (2))) (.pow (.var "b") (.int (2)))) (.int (0))

private theorem impossible (env : String → ℝ)
    (det : nonproportional.Holds .real env) (sq : isotropic.Holds .real env) : False := by
  have two : intValue? (2:ℝ)=some 2 := (intValue?_eq _ _).mpr (by norm_num)
  simp [nonproportional,isotropic,Cond.Holds,Defined,eval,Interp.real,two] at det sq
  have ha : env "a"=0 := by nlinarith [sq_nonneg (env "b")]
  have hb : env "b"=0 := by nlinarith [sq_nonneg (env "a")]
  simp [ha,hb] at det

theorem r5_empty (env : String → ℝ) (gs : ∀ g∈r5.conditions, g.Holds .real env) : False :=
  impossible env (gs r5.conditions[0] (by exact List.getElem_mem ..))
    (gs r5.conditions[1] (by exact List.getElem_mem ..))

theorem r5_real : r5.Holds .real := by
  intro env gs
  exact (r5_empty env gs).elim

theorem r6_empty (env : String → ℝ) (gs : ∀ g∈r6.conditions, g.Holds .real env) : False :=
  impossible env (gs r6.conditions[0] (by exact List.getElem_mem ..))
    (gs r6.conditions[1] (by exact List.getElem_mem ..))

theorem r6_real : r6.Holds .real := by
  intro env gs
  exact (r6_empty env gs).elim

theorem r21_empty (env : String → ℝ) (gs : ∀ g∈r21.conditions, g.Holds .real env) : False :=
  impossible env (gs r21.conditions[0] (by exact List.getElem_mem ..))
    (gs r21.conditions[2] (by exact List.getElem_mem ..))

theorem r21_real : r21.Holds .real := by
  intro env gs
  exact (r21_empty env gs).elim

theorem r26_empty (env : String → ℝ) (gs : ∀ g∈r26.conditions, g.Holds .real env) : False :=
  impossible env (gs r26.conditions[0] (by exact List.getElem_mem ..))
    (gs r26.conditions[1] (by exact List.getElem_mem ..))

theorem r26_real : r26.Holds .real := by
  intro env gs
  exact (r26_empty env gs).elim

theorem r27_empty (env : String → ℝ) (gs : ∀ g∈r27.conditions, g.Holds .real env) : False :=
  impossible env (gs r27.conditions[0] (by exact List.getElem_mem ..))
    (gs r27.conditions[1] (by exact List.getElem_mem ..))

theorem r27_real : r27.Holds .real := by
  intro env gs
  exact (r27_empty env gs).elim

theorem r28_empty (env : String → ℝ) (gs : ∀ g∈r28.conditions, g.Holds .real env) : False :=
  impossible env (gs r28.conditions[0] (by exact List.getElem_mem ..))
    (gs r28.conditions[1] (by exact List.getElem_mem ..))

theorem r28_real : r28.Holds .real := by
  intro env gs
  exact (r28_empty env gs).elim

theorem r29_empty (env : String → ℝ) (gs : ∀ g∈r29.conditions, g.Holds .real env) : False :=
  impossible env (gs r29.conditions[0] (by exact List.getElem_mem ..))
    (gs r29.conditions[1] (by exact List.getElem_mem ..))

theorem r29_real : r29.Holds .real := by
  intro env gs
  exact (r29_empty env gs).elim

theorem r30_empty (env : String → ℝ) (gs : ∀ g∈r30.conditions, g.Holds .real env) : False :=
  impossible env (gs r30.conditions[0] (by exact List.getElem_mem ..))
    (gs r30.conditions[1] (by exact List.getElem_mem ..))

theorem r30_real : r30.Holds .real := by
  intro env gs
  exact (r30_empty env gs).elim

theorem r31_empty (env : String → ℝ) (gs : ∀ g∈r31.conditions, g.Holds .real env) : False :=
  impossible env (gs r31.conditions[0] (by exact List.getElem_mem ..))
    (gs r31.conditions[1] (by exact List.getElem_mem ..))

theorem r31_real : r31.Holds .real := by
  intro env gs
  exact (r31_empty env gs).elim

theorem r33_empty (env : String → ℝ) (gs : ∀ g∈r33.conditions, g.Holds .real env) : False :=
  impossible env (gs r33.conditions[0] (by exact List.getElem_mem ..))
    (gs r33.conditions[1] (by exact List.getElem_mem ..))

theorem r33_real : r33.Holds .real := by
  intro env gs
  exact (r33_empty env gs).elim

theorem r34_empty (env : String → ℝ) (gs : ∀ g∈r34.conditions, g.Holds .real env) : False :=
  impossible env (gs r34.conditions[0] (by exact List.getElem_mem ..))
    (gs r34.conditions[1] (by exact List.getElem_mem ..))

theorem r34_real : r34.Holds .real := by
  intro env gs
  exact (r34_empty env gs).elim

theorem r37_empty (env : String → ℝ) (gs : ∀ g∈r37.conditions, g.Holds .real env) : False :=
  impossible env (gs r37.conditions[0] (by exact List.getElem_mem ..))
    (gs r37.conditions[1] (by exact List.getElem_mem ..))

theorem r37_real : r37.Holds .real := by
  intro env gs
  exact (r37_empty env gs).elim

theorem r38_empty (env : String → ℝ) (gs : ∀ g∈r38.conditions, g.Holds .real env) : False :=
  impossible env (gs r38.conditions[0] (by exact List.getElem_mem ..))
    (gs r38.conditions[1] (by exact List.getElem_mem ..))

theorem r38_real : r38.Holds .real := by
  intro env gs
  exact (r38_empty env gs).elim

theorem r39_empty (env : String → ℝ) (gs : ∀ g∈r39.conditions, g.Holds .real env) : False :=
  impossible env (gs r39.conditions[0] (by exact List.getElem_mem ..))
    (gs r39.conditions[1] (by exact List.getElem_mem ..))

theorem r39_real : r39.Holds .real := by
  intro env gs
  exact (r39_empty env gs).elim

theorem r40_empty (env : String → ℝ) (gs : ∀ g∈r40.conditions, g.Holds .real env) : False :=
  impossible env (gs r40.conditions[0] (by exact List.getElem_mem ..))
    (gs r40.conditions[1] (by exact List.getElem_mem ..))

theorem r40_real : r40.Holds .real := by
  intro env gs
  exact (r40_empty env gs).elim

theorem r41_empty (env : String → ℝ) (gs : ∀ g∈r41.conditions, g.Holds .real env) : False :=
  impossible env (gs r41.conditions[0] (by exact List.getElem_mem ..))
    (gs r41.conditions[1] (by exact List.getElem_mem ..))

theorem r41_real : r41.Holds .real := by
  intro env gs
  exact (r41_empty env gs).elim

theorem r42_empty (env : String → ℝ) (gs : ∀ g∈r42.conditions, g.Holds .real env) : False :=
  impossible env (gs r42.conditions[0] (by exact List.getElem_mem ..))
    (gs r42.conditions[1] (by exact List.getElem_mem ..))

theorem r42_real : r42.Holds .real := by
  intro env gs
  exact (r42_empty env gs).elim

end OSR.Lp54Tangent
