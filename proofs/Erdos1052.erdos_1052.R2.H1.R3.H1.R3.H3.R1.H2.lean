import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1
-- Credit: @dogaozden

namespace OMA.Helpers

theorem sw1052_two_pow_add_one_odd {a : ℕ} (ha : 1 ≤ a) : Odd (2 ^ a + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  rw [pow_succ]
  exact ⟨2 ^ k, by ring⟩

theorem sw1052_factorization_two_eq_padicValNat {n : ℕ} (hn : n ≠ 0) :
    n.factorization 2 = padicValNat 2 n := by
  rw [Nat.factorization_def n Nat.prime_two]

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
    obtain ⟨k, hk⟩ := hodd
    have : 2 ^ n.factorization 2 + 1 = 2 * (2 ^ (n.factorization 2) / 2) + 1 := by
      have : 2 ^ n.factorization 2 = 2 * 2 ^ (n.factorization 2 - 1) := by
        obtain ⟨j, hj⟩ : ∃ j, n.factorization 2 = j + 1 := ⟨n.factorization 2 - 1, by omega⟩
        rw [hj, pow_succ]; ring
      rw [this]
      have : 2 * 2 ^ (n.factorization 2 - 1) / 2 = 2 ^ (n.factorization 2 - 1) := by
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
      rw [this]
    rw [this] at hpdvd
    have h2dvd : 2 ∣ 2 * (2 ^ (n.factorization 2 - 1)) := Dvd.intro _ rfl
    have := Nat.dvd_add_iff_left h2dvd
    omega
  · rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
    have h2 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
      rw [← hsum]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, hpos.ne'⟩)
    have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
      have hodd := OMA.Helpers.sw1052_two_pow_add_one_odd (a := n.factorization 2) (by omega)
      exact (Nat.coprime_two_right).mpr hodd
    exact hpp.dvd_of_dvd_pow (hpdvd.trans (hcop.dvd_of_dvd_mul_left h2))
