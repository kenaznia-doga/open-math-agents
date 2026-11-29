import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R2.H2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro P e
  have key : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, Nat.mul_mod, ih] <;> norm_num
  have hne : ∀ p ∈ P, (1 + p ^ e p) ≠ 0 := fun p _ => by positivity
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨_, h3, ⟨k, hk⟩⟩ := hp
        apply Nat.prime_three.factorization_pos_of_dvd (by positivity)
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h3, hk, key] <;> norm_num
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
