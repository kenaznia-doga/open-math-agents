import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3

-- Step Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R1.H1.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H1

open EuclideanGeometry
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): fibre bound and Cauchy–Schwarz for line-injective triple families. -/

private lemma od_cs {S : Finset ℝ²} (T : Finset (S × S × S)) (g h : S × S × S → S)
    (hgh : ∀ e ∈ T, ∀ e' ∈ T, g e = g e' → h e = h e' → e = e') (δ : ℝ) (hδ : 0 < δ)
    (hT : δ * (S.card : ℝ) ^ 2 ≤ T.card) :
    (∀ x : S, (T.filter (fun e => g e = x)).card ≤ S.card) ∧
    δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => g e = x)).card : ℝ) ^ 2 := by
  have hfib : ∀ x : S, (T.filter (fun e => g e = x)).card ≤ S.card := by
    intro x
    have h1 : (T.filter (fun e => g e = x)).card ≤ (Finset.univ : Finset S).card := by
      apply Finset.card_le_card_of_injOn h
      · intro e _
        exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro e he e' he' hee
        have m1 := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have m2 := Finset.mem_filter.mp (Finset.mem_coe.mp he')
        exact hgh e m1.1 e' m2.1 (m1.2.trans m2.2.symm) hee
    rw [Finset.card_univ, Fintype.card_coe] at h1
    exact h1
  refine ⟨hfib, ?_⟩
  have hsum : (T.card : ℝ) = ∑ x : S, ((T.filter (fun e => g e = x)).card : ℝ) := by
    have := Finset.card_eq_sum_card_fiberwise (f := g) (s := T) (t := Finset.univ)
      (by intro e _; exact Finset.mem_coe.mpr (Finset.mem_univ _))
    exact_mod_cast this
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S))
    (f := fun x => ((T.filter (fun e => g e = x)).card : ℝ))
  rw [Finset.card_univ, Fintype.card_coe, ← hsum] at hcs
  have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hQ : 0 ≤ ∑ x : S, ((T.filter (fun e => g e = x)).card : ℝ) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have h2 : (δ * (S.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hT 2
  rcases hn.lt_or_eq with hpos | hzero
  · have hm : (S.card : ℝ) * (δ ^ 2 * (S.card : ℝ) ^ 3) ≤
        (S.card : ℝ) * ∑ x : S, ((T.filter (fun e => g e = x)).card : ℝ) ^ 2 := by
      nlinarith [h2, hcs]
    exact le_of_mul_le_mul_left hm hpos
  · rw [← hzero]
    have hz3 : δ ^ 2 * (0 : ℝ) ^ 3 = 0 := by ring
    rw [hz3]
    exact hQ

theorem leaf : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H1
  intro δ hδ S T hinj hT
  refine od_cs T (fun e => e.2.1) (fun e => e.1) ?_ δ hδ hT
  intro e he e' he' h1 h2
  apply hinj he he'
  show line[ℝ, ((e.1 : S) : ℝ²), ((e.2.1 : S) : ℝ²)] =
    line[ℝ, ((e'.1 : S) : ℝ²), ((e'.2.1 : S) : ℝ²)]
  rw [show e.1 = e'.1 from h2, show e.2.1 = e'.2.1 from h1]

end ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3.H1 := ODStep_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R3_H1.leaf
