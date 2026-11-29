import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

namespace E1052H3R2H3

lemma card_le_sum_of_one_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) : s.card ≤ ∑ x ∈ s, f x := by
  calc s.card = ∑ _x ∈ s, 1 := by simp
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum h

end E1052H3R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n _hn S R _hS4 _ha1 _hsum2 _heven _hmod3 hcard _hge _hlt _hprod
  -- R.card ≤ 0, i.e. R is empty
  by_contra hR
  have hRpos : 1 ≤ R.card := Nat.one_le_iff_ne_zero.mpr (fun h => hR (le_of_eq h.symm))
  -- each element of R contributes at least 1 to the sum over primeFactors.erase 2
  have hge1 : ∀ q ∈ R, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    obtain ⟨hqmem, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    obtain ⟨k, hk⟩ := (hqp.odd_of_ne_two hq2).pow (n := n.factorization q)
    have hdvd : 2 ∣ 1 + q ^ n.factorization q := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hRsub : R ⊆ n.primeFactors.erase 2 := by
    intro q hq
    obtain ⟨hqmem, hq2, -⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_erase.mpr ⟨hq2, hqmem⟩
  have hRle : R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 :=
    E1052H3R2H3.card_le_sum_of_one_le R _ hge1
  have hsum_le : ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset hRsub
  have hScard : S.card ≤ (S.filter (fun p => p % 4 = 3)).card + S.card := by
    have := Finset.card_filter_le S (fun p => p % 4 = 3)
    omega
  omega
