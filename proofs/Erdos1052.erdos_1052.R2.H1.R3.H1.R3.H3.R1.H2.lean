import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R1
-- Credit: @dogaozden

namespace OMA.Helpers

theorem erdos1052_h2_aux (n : ℕ) (h : OMA.Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ≤ n.factorization 2) :
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 ∧
    Odd (2 ^ n.factorization 2 + 1) ∧
    n.factorization 2 = padicValNat 2 n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect h
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    have : Even (2 ^ n.factorization 2) := by
      rw [even_iff_two_dvd]
      exact dvd_pow_self 2 (by omega)
    exact Nat.Even.add_odd this odd_one
  have hpad : n.factorization 2 = padicValNat 2 n := by
    rw [padicValNat_def hpos.ne']
  refine ⟨?_, hodd, hpad⟩
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hpprime, hpdvd, _⟩ := hp
  have hpdvd' : p ∣ 2 ^ n.factorization 2 + 1 := hpdvd
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have h2dvd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := by
      have := Nat.dvd_sub hpdvd' h2dvd
      simpa using this
    omega
  have hpdvdn : p ∣ n := by
    have hdvd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [← hsum]
      exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd', hpos.ne'⟩)
    have hcop : Nat.Coprime p (1 + p ^ n.factorization p) := by
      have : Nat.Coprime p (p ^ n.factorization p) := Nat.coprime_pow_right_iff.mpr (Or.inr (by rfl))
      simpa [add_comm] using Nat.Coprime.symm (Nat.coprime_add_one_left_iff.mpr (by
        rw [Nat.coprime_comm]
        exact Nat.coprime_pow_right_iff.mpr (Or.inr (by rfl))))
    rw [Finset.mul_prod_erase _ _ (Nat.mem_primeFactors.mpr ⟨hpprime, hpdvd', hpos.ne'⟩)] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  rw [Finset.mem_erase, Nat.mem_primeFactors]
  exact ⟨hpne2, hpprime, hpdvdn, hpos.ne'⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 := by
  intro n hn h3 hdvd
  exact OMA.Helpers.erdos1052_h2_aux n hn h3
