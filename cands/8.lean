import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ
  refine ⟨1, 1, one_pos, 0, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hNC C hC hCmem
  by_cases hC0 : C = ∅
  · subst hC0
    refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, ?_, ?_⟩
    · simp
    · simp only [Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
  · exfalso
    have hpos : 0 < C.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC0)
    have hU : 0 < (W1 ∪ W2 ∪ W3).card := by
      have h1 : (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by
        have hle : C.card ≤ W1.card * W2.card * W3.card := by
          have h1 : C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := by
            rw [Finset.card_univ]
            exact Finset.card_le_univ C
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
            Fintype.card_coe] at h1
          exact h1
        have h2 : W1.card ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_le_card (Finset.subset_union_left)
        have h3 : W2.card ≤ (W1 ∪ W2 ∪ W3).card :=
          Finset.card_le_card ((Finset.subset_union_right).trans Finset.subset_union_left)
        have h4 : W3.card ≤ (W1 ∪ W2 ∪ W3).card :=
          Finset.card_le_card ((Finset.subset_union_right).trans Finset.subset_union_right)
        calc (C.card : ℝ) ≤ (W1.card * W2.card * W3.card : ℕ) := by exact_mod_cast hle
          _ = (W1.card : ℝ) * W2.card * W3.card := by push_cast; ring
          _ ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) * (W1 ∪ W2 ∪ W3).card *
              (W1 ∪ W2 ∪ W3).card := by
              apply mul_le_mul
              · exact mul_le_mul (by exact_mod_cast h2) (by exact_mod_cast h3) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              · exact_mod_cast h4
              · exact Nat.cast_nonneg _
              · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          _ = ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by ring
      have h2 : (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := h1
      have h3 : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hpos
      have h4 : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ (C.card : ℝ) := hC
      have h5 : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 :=
        le_trans h4 h2
      by_contra h
      push Not at h
      have h6 : ((W1 ∪ W2 ∪ W3).card : ℝ) = 0 := by
        have : (W1 ∪ W2 ∪ W3).card = 0 := by omega
        exact_mod_cast this
      rw [h6] at h5
      simp at h5
      have : (C.card : ℝ) ≤ 0 := by
        rw [h6] at h2
        simpa using h2
      linarith
    exact Nat.pos_iff_ne_zero.mp hU
  · have h1 : (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by
      have hle : C.card ≤ W1.card * W2.card * W3.card := by
        have h1 : C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := by
          rw [Finset.card_univ]
          exact Finset.card_le_univ C
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          Fintype.card_coe] at h1
        exact h1
      have h2 : W1.card ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_le_card (Finset.subset_union_left)
      have h3 : W2.card ≤ (W1 ∪ W2 ∪ W3).card :=
        Finset.card_le_card ((Finset.subset_union_right).trans Finset.subset_union_left)
      have h4 : W3.card ≤ (W1 ∪ W2 ∪ W3).card :=
        Finset.card_le_card ((Finset.subset_union_right).trans Finset.subset_union_right)
      calc (C.card : ℝ) ≤ (W1.card * W2.card * W3.card : ℕ) := by exact_mod_cast hle
        _ = (W1.card : ℝ) * W2.card * W3.card := by push_cast; ring
        _ ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) * (W1 ∪ W2 ∪ W3).card *
            (W1 ∪ W2 ∪ W3).card := by
            apply mul_le_mul
            · exact mul_le_mul (by exact_mod_cast h2) (by exact_mod_cast h3) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact_mod_cast h4
            · exact Nat.cast_nonneg _
            · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by ring
    have hpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hpos
    have h5 : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 :=
      le_trans hC h1
    have hU : 0 < (W1 ∪ W2 ∪ W3).card := by
      by_contra h
      push Not at h
      have h6 : (W1 ∪ W2 ∪ W3).card = 0 := by omega
      rw [h6] at h5
      simp at h5
      have : (C.card : ℝ) ≤ 0 := by
        rw [h6] at h1
        simpa using h1
      linarith
    have hU' : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by exact_mod_cast hU
    have h6 : δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 ≤ (C.card : ℝ) := hC
    have h7 : (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := h1
    have h8 : δ ≤ 1 := by
      have hcube : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by positivity
      nlinarith
    have h9 : (1 : ℝ) ≤ δ := by nlinarith
    linarith
