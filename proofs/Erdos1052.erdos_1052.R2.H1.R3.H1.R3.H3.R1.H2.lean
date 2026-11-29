import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1
-- Credit: @dogaozden
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ≤ n.factorization 2 →
--   2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
--   (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
--   Odd (2 ^ n.factorization 2 + 1) ∧
--   n.factorization 2 = padicValNat 2 n

namespace OMA.Helpers

-- The oddness part: 2^a + 1 is odd for a ≥ 1.
theorem sw1052_two_pow_add_one_odd {a : ℕ} (ha : 1 ≤ a) : Odd (2 ^ a + 1) := by
  have h : 2 ^ a = 2 * 2 ^ (a - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h]
  exact ⟨2 ^ (a - 1), by ring⟩

-- The factorization part: for n ≠ 0, n.factorization 2 = padicValNat 2 n.
theorem sw1052_factorization_two_eq_padicValNat {n : ℕ} (hn : n ≠ 0) :
    n.factorization 2 = padicValNat 2 n := by
  rw [Nat.factorization_def n Nat.prime_two]
  exact (padicValNat.eq_padicValNat_iff _).mpr rfl

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 := by
  intro n hn ha hdvd
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  refine ⟨?_, OMA.Helpers.sw1052_two_pow_add_one_odd (by omega),
    OMA.Helpers.sw1052_factorization_two_eq_padicValNat hpos.ne'⟩
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpp, hpdvd, hp0⟩ := hp
  rw [Finset.mem_erase, Nat.mem_primeFactors]
  refine ⟨?_, hpp, ?_, hpos.ne'⟩
  · rintro rfl
    have hodd := OMA.Helpers.sw1052_two_pow_add_one_odd (a := n.factorization 2) (by omega)
    exact hodd.ne_two (by simpa using hpdvd)
  · rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
    have h2 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [← hsum]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hpos.ne'⟩)
    exact hpp.dvd_of_dvd_pow (hpdvd.trans h2)
