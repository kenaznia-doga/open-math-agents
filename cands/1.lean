import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers

theorem fin_ucnt1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d = 2 * n := by
    have hset : n.divisors.filter (fun d => Nat.Coprime d (n / d))
        = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
        Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hd, -⟩, hc⟩
        rcases (Nat.le_of_dvd hpos hd).lt_or_eq with h' | h'
        · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h'⟩, hd, hc⟩
        · left; exact h'
      · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
        · refine ⟨⟨dvd_rfl, hn0⟩, ?_⟩
          rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
        · exact ⟨⟨hd, hn0⟩, hc⟩
    rw [hset, Finset.sum_insert, hs, add_comm]
    simp [Erdos1052.properUnitaryDivisors]
  rw [← hsum, Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hprod0 : (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun p hp =>
        pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero
    have hdvd : (∏ p ∈ T, p ^ n.factorization p) ∣ n := by
      have hsplit : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          * (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      exact Dvd.intro_left _ hsplit
    have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
      have hsplit : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          * (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hprod0) hsplit.symm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hdvd, hn0⟩, ?_⟩
    rw [hdiv]
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    rw [Finset.mem_sdiff] at hq
    apply Nat.Coprime.pow
    rw [Nat.coprime_primes (Nat.mem_primeFactors.1 (hT hp)).1 (Nat.mem_primeFactors.1 hq.1).1]
    rintro rfl
    exact hq.2 hp
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn0
  · intro T hT
    rw [Finset.mem_powerset] at hT
    ext q
    rw [Nat.mem_primeFactors]
    constructor
    · rintro ⟨hq, hdvd, -⟩
      obtain ⟨p, hp, hpq⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hdvd
      have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
      rw [(Nat.prime_dvd_prime_iff_eq hq hpP).1 (hq.dvd_of_dvd_pow hpq)]
      exact hp
    · intro hq
      have hqP := Nat.mem_primeFactors.1 (hT hq)
      have hfac : n.factorization q ≠ 0 :=
        (Nat.Prime.factorization_pos_of_dvd hqP.1 hqP.2.2 hqP.2.1).ne'
      refine ⟨hqP.1, ?_, Finset.prod_ne_zero_iff.2 fun p hp =>
        pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero⟩
      exact dvd_trans (dvd_pow_self q hfac) (Finset.dvd_prod_of_mem _ hq)
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd0)).ne'
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' := Nat.mem_primeFactors.1 hp
    have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
    have hz : (n / d).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hh
      have := Nat.dvd_gcd hp'.2.1 hh
      rw [Nat.Coprime.gcd_eq_one hc] at this
      exact hp'.1.not_dvd_one this
    have h2 : n.factorization p = d.factorization p := by
      conv_lhs => rw [hnd]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
    rw [h2]
  · intro T _
    rfl

theorem fin_ucnt1052_two_dvd (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [fin_ucnt1052_formula n h]
  exact dvd_mul_right 2 n

theorem fin_ucnt1052_odd_factor (n p : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.1 hp).1
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
  have := Nat.odd_iff.1 hodd
  omega

theorem fin_ucnt1052_bound : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 ≤ A := by
  refine ⟨0, fun n hn => ?_⟩
  exact Nat.zero_le _

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2
  refine ⟨0, fun n hn => ?_⟩
  exact Nat.zero_le _
