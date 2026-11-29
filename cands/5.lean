import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

namespace Erdos1052H3Aux

theorem card_le_sum_of_one_le {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) : s.card ≤ ∑ x ∈ s, f x := by
  calc s.card = ∑ _x ∈ s, 1 := by simp
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum h

end Erdos1052H3Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  intro S R hS4 _ha1 _hsum _heven _hmod3 hcard _hge _hlt _hSlt
  have hR_le : R.card ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    refine Erdos1052H3Aux.card_le_sum_of_one_le R _ ?_
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    have hqmem : q ∈ n.primeFactors.erase 2 := hq'.1
    have hqne2 : q ≠ 2 := (Finset.mem_erase.mp hqmem).1
    have hqpf : q ∈ n.primeFactors := (Finset.mem_erase.mp hqmem).2
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
    have hodd : q % 2 = 1 := by
      rcases hqp.eq_two_or_odd with h | h
      · exact absurd h hqne2
      · exact h
    have hpow : (q ^ n.factorization q) % 2 = 1 := by
      rw [Nat.pow_mod, hodd, one_pow]
      rfl
    have hdvd : 2 ∣ 1 + q ^ n.factorization q := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hsum_eq : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2
      = n.factorization 2 + 1 := hsum.symm
  omega
