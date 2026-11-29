import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3
import Mathlib

namespace ProofR2H1R2H2R3H2

open OMA.R_Erdos1052_erdos_1052_R2

theorem h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H2 := by
  intro n hn
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hS4 hsum2 hge1
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hnpos.ne'
  rw [sum_udiv_eq_prod hn0] at hsum
  have hodd_part : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisjRS : Disjoint R S := by
    refine Finset.disjoint_left.mpr fun p hpR hpS => ?_
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have h2dvd_each : ∀ p ∈ R ∪ S, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp' : p ∈ n.primeFactors.erase 2 := hodd_part ▸ hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp'
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := hodd.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hpow2_dvd : 2 ^ (R.card + S.card) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.card_union_of_disjoint hdisjRS]
    have h1 : ∏ _p ∈ R ∪ S, (2 : ℕ) ∣ ∏ p ∈ R ∪ S, (1 + p ^ n.factorization p) :=
      Finset.prod_dvd_prod_of_dvd _ _ h2dvd_each
    simpa [Finset.prod_const] using h1
  have hsub_pf : R ∪ S ⊆ n.primeFactors := by
    rw [← hodd_part]; exact Finset.erase_subset 2 _
  have hpow2_2n : 2 ^ (R.card + S.card) ∣ 2 * n := by
    rw [← hsum]
    exact hpow2_dvd.trans (Finset.prod_dvd_prod_of_subset (R ∪ S) n.primeFactors _ hsub_pf)
  have hcnt : S.card + R.card ≤ n.factorization 2 + 1 := by
    have hv := (Nat.factorization_le_iff_dvd (by positivity : 2 ^ (R.card + S.card) ≠ 0)
      (by positivity : 2 * n ≠ 0)).mpr hpow2_2n 2
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  have hcard_le : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 := by
    have h1 : (S.filter (fun p => p % 4 = 3)).card ≤ S.card := Finset.card_filter_le _ _
    have h2 : S.card + R.card ≤ n.factorization 2 + 1 := hcnt
    omega
  refine ⟨?_, ?_, hcard_le⟩
  · intro q hq hqeven
    obtain ⟨hqpf, hq2, hqne1⟩ := Finset.mem_filter.mp hq
    have hpos : 0 < n.factorization q :=
      (Nat.prime_of_mem_primeFactors hqpf).factorization_pos_of_dvd hn0
        (Nat.dvd_of_mem_primeFactors hqpf)
    have hqge2 : 2 ≤ n.factorization q := by omega
    have hqodd : Odd q := (Nat.prime_of_mem_primeFactors hqpf).odd_of_ne_two hq2
    -- q odd and exponent even >= 2, so q ^ e is an odd square, so 1 + q^e = 2 mod 4,
    -- hence factorization at 2 equals 1.
    obtain ⟨m, hm⟩ := hqeven
    have hsq : q ^ n.factorization q = (q ^ m) ^ 2 := by
      rw [hm, pow_mul]
    have hodd2 : Odd ((q ^ m) ^ 2) := (hqodd.pow).pow
    obtain ⟨k, hk⟩ := hodd2
    -- 1 + (2k+1)^2 ... actually just need 1 + x^2 with x odd is 2 mod 4
    have hmod : (1 + q ^ n.factorization q) % 4 = 2 := by
      rw [hsq, hk]
      have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
      rw [this]; omega
    have hdvd2 : 2 ∣ 1 + q ^ n.factorization q := by omega
    have hnot4 : ¬ 4 ∣ 1 + q ^ n.factorization q := by omega
    have hne : 1 + q ^ n.factorization q ≠ 0 := by
      have := (Nat.prime_of_mem_primeFactors hqpf).pos
      positivity
    have hfac2 := (Nat.factorization_le_iff_dvd (by norm_num : (2:ℕ) ≠ 0) hne).mpr hdvd2 2
    have hfac4 := (Nat.factorization_le_iff_dvd (by norm_num : (4:ℕ) ≠ 0) hne).mpr
    have h2f : (2:ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    rw [h2f] at hfac2
    have hnot4' : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by
      intro hge
      apply hnot4
      have h4 : (4:ℕ) = 2 ^ 2 := by norm_num
      have hd : 2 ^ 2 ∣ 1 + q ^ n.factorization q :=
        (Nat.factorization_le_iff_dvd (by norm_num : (2^2:ℕ) ≠ 0) hne).mp (by
          rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
          exact hge)
      rwa [← h4] at hd
    omega
  · intro p hp hpmod
    have hdvd : 4 ∣ 1 + p := by omega
    have h1p : 2 ≤ (1 + p).factorization 2 := by
      have hfac := (Nat.factorization_le_iff_dvd (by norm_num : (4:ℕ) ≠ 0)
        (by omega : 1 + p ≠ 0)).mpr hdvd 2
      have h4 : (4:ℕ) = 2 ^ 2 := by norm_num
      rw [h4, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
      exact hfac
    exact h1p

end ProofR2H1R2H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3.H2 :=
  ProofR2H1R2H2R3H2.h2
