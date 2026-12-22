module

public import OSR.Handoff.BinomialSplit
public import OSR.Handoff.LinearSplit
public import OSR.Handoff.ScaleEndpoint
public import OSR.IntegrationFindings

@[expose] public section

/-! Corrected variants (V1-R-005g). The source rules remain refuted. -/
namespace OSR.BinomialCorrections
open OSR OSR.Calculus OSR.IntegrationFindings

def entries : List CEntry := [
  { rule := OSR.ScaleReduction.rubi1132r83Lower, ruleDecl := ``OSR.ScaleReduction.rubi1132r83Lower,
    proofs := [(.real, ``OSR.ScaleReduction.rubi1132r83Lower_real), (.complex, ``OSR.ScaleReduction.rubi1132r83Lower_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_2_r83: replace the substitution by a recurrence lowering p. Append p > 0 and m+1+n p ≠ 0; c may vanish.",
      recFinding] },
  { rule := OSR.ScaleReduction.rubi1132r83Endpoint, ruleDecl := ``OSR.ScaleReduction.rubi1132r83Endpoint,
    proofs := [(.real, ``OSR.ScaleReduction.rubi1132r83Endpoint_real), (.complex, ``OSR.ScaleReduction.rubi1132r83Endpoint_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_2_r83: replace the substitution by x (d x)^m/(m+1) under the appended conditions p = 0 and m+1 ≠ 0."] },
  { rule := OSR.BinomialSplit.rubi1135r30Split, ruleDecl := ``OSR.BinomialSplit.rubi1135r30Split,
    proofs := [(.real, ``OSR.BinomialSplit.rubi1135r30Split_real), (.complex, ``OSR.BinomialSplit.rubi1135r30Split_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_3_5_r30: split off c+d x^n directly instead of dividing by b. No extra conditions.",
      recFinding] },
  { rule := OSR.LinearParts.rubi1113r30Parts, ruleDecl := ``OSR.LinearParts.rubi1113r30Parts,
    proofs := [(.real, ``OSR.LinearParts.rubi1113r30Parts_real), (.complex, ``OSR.LinearParts.rubi1113r30Parts_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r30: integrate the first factor by parts instead of dividing by two determinants. Append b ≠ 0, n ≠ 0 and p ≠ 0 to keep the coefficient and both lowered powers defined.",
      recFinding] },
  { rule := OSR.LinearSplit.rubi1113r26Split, ruleDecl := ``OSR.LinearSplit.rubi1113r26Split,
    proofs := [(.real, ``OSR.LinearSplit.rubi1113r26Split_real), (.complex, ``OSR.LinearSplit.rubi1113r26Split_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r26: replace the rational recurrence by splitting off c+d x, lowering n without division. No extra conditions.",
      recFinding] },
  { rule := OSR.LinearSplit.rubi1113r28Split, ruleDecl := ``OSR.LinearSplit.rubi1113r28Split,
    proofs := [(.real, ``OSR.LinearSplit.rubi1113r28Split_real), (.complex, ``OSR.LinearSplit.rubi1113r28Split_complex)],
    findings := [
      "corrected: corrects integration.rubi_1_1_1_3_r28: replace the rational recurrence by splitting off c+d x, lowering n without division. No extra conditions.",
      recFinding] },
  { rule := OSR.LinearSplit.release4173_1113r29Split, ruleDecl := ``OSR.LinearSplit.release4173_1113r29Split,
    proofs := [(.real, ``OSR.LinearSplit.release4173_1113r29Split_real), (.complex, ``OSR.LinearSplit.release4173_1113r29Split_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_3_r29: replace the rational recurrence by splitting off c+d x, lowering n without division. No extra conditions.",
      recFinding] },
  { rule := OSR.LinearSplit.release4173_1113r31Split, ruleDecl := ``OSR.LinearSplit.release4173_1113r31Split,
    proofs := [(.real, ``OSR.LinearSplit.release4173_1113r31Split_real), (.complex, ``OSR.LinearSplit.release4173_1113r31Split_complex)],
    findings := [
      "corrected: corrects integration.release4173_1_1_1_3_r31: replace the rational recurrence by splitting off c+d x, lowering n without division. No extra conditions.",
      recFinding] }]

theorem entries_wellFormed : ∀ e ∈ entries,
    (if e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst then e.rule.recOk else e.rule.wellFormed) = true := by
  intro e he
  simp only [entries, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end OSR.BinomialCorrections
