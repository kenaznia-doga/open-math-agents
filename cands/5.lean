import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ
  refine ⟨1, 1 / 2, by norm_num, 0, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hN hnc C hC hCmem
  have hCsub : C.card ≤ W1.card * W2.card * W3.card := by
    have h1 : C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := Finset.card_le_univ C
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Fintype.card_coe, Fintype.card_coe] at h1
    exact h1
  have hU : (W1 ∪ W2 ∪ W3).card ≤ W1.card + W2.card + W3.card := by
    have h := Finset.card_union_le W1 W2
    have h2 := Finset.card_union_le (W1 ∪ W2) W3
    omega
  have hW1 : W1.card ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_le_card (Finset.subset_union_left)
  have hW2 : W2.card ≤ (W1 ∪ W2 ∪ W3).card := by
    refine Finset.card_le_card ?_
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hW3 : W3.card ≤ (W1 ∪ W2 ∪ W3).card := Finset.card_le_card (Finset.subset_union_right)
  have hprod : W1.card * W2.card * W3.card ≤ (W1 ∪ W2 ∪ W3).card ^ 3 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul hW1 hW2) hW3
    calc W1.card * W2.card * W3.card = (W1.card * W2.card) * W3.card := rfl
      _ ≤ ((W1 ∪ W2 ∪ W3).card * (W1 ∪ W2 ∪ W3).card) * (W1 ∪ W2 ∪ W3).card := this
      _ = (W1 ∪ W2 ∪ W3).card ^ 3 := by ring
  have hCR : (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by
    have : (C.card : ℝ) ≤ ((W1.card * W2.card * W3.card : ℕ) : ℝ) := by exact_mod_cast hCsub
    have : ((W1.card * W2.card * W3.card : ℕ) : ℝ) ≤ (((W1 ∪ W2 ∪ W3).card ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hprod
    linarith
  have hδ1 : δ ≤ 1 := by
    by_contra h
    push Not at h
    have hpos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by
      have : 0 < (W1 ∪ W2 ∪ W3).card := by
        rcases Nat.eq_zero_or_pos (W1 ∪ W2 ∪ W3).card with h0 | h0
        · rw [h0] at hN; omega
        · exact h0
      positivity
    nlinarith [hC, hCR]
  have hU0 : (W1 ∪ W2 ∪ W3).card = 0 := by
    by_contra h
    push Not at h
    have hpos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by
      have : 0 < (W1 ∪ W2 ∪ W3).card := Nat.pos_of_ne_zero h
      positivity
    have hC0 : C.card = 0 := by
      have : (C.card : ℝ) ≤ 0 := by nlinarith [hC, hCR, hδ1, hδ, hpos]
      have : (C.card : ℝ) ≤ 0 := this
      have : C.card = 0 := by
        have : (C.card : ℝ) = 0 := le_antisymm this (by positivity)
        exact_mod_cast this
      exact this
    have hCmem0 : ∀ e ∈ C, False := by
      intro e he
      have := hCmem e he
      exact absurd he (by rw [hC0]; simp)
    rw [Finset.eq_empty_iff_forall_notMem] at hC0
    exact hC0 ▸ rfl
  have hUempty : W1 ∪ W2 ∪ W3 = ∅ := Finset.card_eq_zero.mp hU0
  have hW1e : W1 = ∅ := by
    have : W1 ⊆ (∅ : Finset ℝ²) := hUempty ▸ Finset.subset_union_left
    exact Finset.eq_empty_of_subset_empty this
  have hW2e : W2 = ∅ := by
    have h : W2 ⊆ (∅ : Finset ℝ²) := by
      rw [← hUempty]
      intro x hx
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
    exact Finset.eq_empty_of_subset_empty h
  have hW3e : W3 = ∅ := by
    have h : W3 ⊆ (∅ : Finset ℝ²) := by
      rw [← hUempty]
      exact Finset.subset_union_right
    exact Finset.eq_empty_of_subset_empty h
  have hCempty : C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have h1 : e.1 ∈ W1 := e.1.2
    rw [hW1e] at h1
    exact absurd h1 (Finset.notMem_empty _)
  refine ⟨1, one_ne_zero, by simp, ?_⟩
  have : (W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) (1 : MvPolynomial (Fin 2) ℝ) = 0) = ∅ := by
    rw [hUempty]
    simp
  rw [this]
  simp
