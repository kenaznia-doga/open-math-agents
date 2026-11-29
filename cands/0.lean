import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R1.H2
-- H2 := ∃ A, ∀ n, IsUnitaryPerfect n → n.factorization 2 ≤ A
--
-- This hypothesis is FALSE: 2^(2^m - 1) is unitary perfect for every m, and its factorization
-- at 2 equals 2^m - 1, which is unbounded.  We prove the negation.

namespace OMA.Helpers1052

theorem pow_two_sub_one_isUnitaryPerfect (m : ℕ) :
    Erdos1052.IsUnitaryPerfect (2 ^ (2 ^ m - 1)) := by
  have hpos : 0 < 2 ^ (2 ^ m - 1) := by positivity
  refine ⟨?_, hpos⟩
  set k := 2 ^ m - 1 with hk
  set N := 2 ^ k with hN
  have hN0 : N ≠ 0 := by positivity
  have hclass : ∀ d ∈ N.divisors, d.Coprime (N / d) → d = 1 ∨ d = N := by
    intro d hd hc
    rw [Nat.mem_divisors] at hd
    obtain ⟨hdvd, -⟩ := hd
    obtain ⟨b, hb⟩ := hdvd
    have hd2 : d = 2 ^ b := hb.symm
    have hbk : b ≤ k := by
      have := Nat.le_of_dvd (by positivity : 0 < 2 ^ k) (by rw [hN]; exact hdvd)
      rwa [hd2] at this
    have hN2 : N / d = 2 ^ (k - b) := by
      rw [hN, hd2, ← pow_sub _ hbk]
    rw [hN2] at hc
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · left; rw [hd2, hb0, pow_zero]
    rcases Nat.eq_zero_or_pos (k - b) with hkb | hkb
    · right; rw [hd2]; congr 1; omega
    · exfalso
      have h1 : ¬ Nat.Coprime (2 ^ b) (2 ^ (k - b)) := by
        intro hcc
        have hdvd : 2 ∣ 2 ^ b := dvd_pow_self 2 hb0.ne'
        have hdvd2 : 2 ∣ 2 ^ (k - b) := dvd_pow_self 2 hkb.ne'
        have := Nat.dvd_gcd hdvd hdvd2
        rw [hcc.gcd_eq_one] at this
        exact absurd this (by norm_num)
      exact h1 hc
  have hfilter : N.divisors.filter (fun d => d.Coprime (N / d)) = {1, N} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      exact hclass d hd.1 hd.2
    · rintro (rfl | rfl)
      · refine ⟨Nat.one_mem_divisors.2 hN0, ?_⟩
        rw [Nat.div_one]; exact Nat.coprime_one_right _
      · refine ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN0⟩, ?_⟩
        rw [Nat.div_self (by positivity)]
        exact Nat.coprime_one_right _
  have hsum : ∑ d ∈ N.divisors.filter (fun d => d.Coprime (N / d)), d = 1 + N := by
    rw [hfilter, Finset.sum_pair (by rw [hN]; positivity)]
    ring
  have hset : N.divisors.filter (fun d => d.Coprime (N / d))
      = insert N (Erdos1052.properUnitaryDivisors N) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hpos hd).lt_or_eq with h' | h'
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h'⟩, hd, hc⟩
      · left; exact h'
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hN0⟩, ?_⟩
        rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hN0⟩, hc⟩
  have hproper : ∑ i ∈ Erdos1052.properUnitaryDivisors N, i = N := by
    have hsplit := hsum
    rw [hset, Finset.sum_insert] at hsplit
    · have : N + ∑ i ∈ Erdos1052.properUnitaryDivisors N, i = 1 + N := hsplit
      omega
    · simp [Erdos1052.properUnitaryDivisors]
  omega

theorem factorization_two_pow (m : ℕ) :
    (2 ^ (2 ^ m - 1)).factorization 2 = 2 ^ m - 1 := by
  rw [Nat.factorization_def _ Nat.prime_two]
  exact padicValNat.prime_pow

end OMA.Helpers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2
  exfalso
  rintro ⟨A, hA⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, A < 2 ^ m - 1 := by
    obtain ⟨m, hm⟩ := Nat.exists_lt_pow (by norm_num : 1 < 2) (A + 1)
    exact ⟨m, by have : 1 ≤ 2 ^ m := Nat.one_le_pow m (by norm_num); omega⟩
  have h := hA (2 ^ (2 ^ m - 1)) (OMA.Helpers1052.pow_two_sub_one_isUnitaryPerfect m)
  rw [OMA.Helpers1052.factorization_two_pow] at h
  omega
