import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.Helpers1052R3H2R2H2R3H3R1

-- The factor 1 + 2^a of the prime 2 is odd and divides 2^(a+1) * (odd part), so it divides
-- the odd part. (Reproduced from the merged reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2.H2.R3.H1.)
theorem two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have hpos := hn.2
    have hs := hn.1
    have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
      have hset : Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors
          = insert n (Erdos1052.properUnitaryDivisors n) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hd, -⟩, hc⟩
          rcases (Nat.le_of_dvd hpos hd).lt_or_eq with h | h
          · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h⟩, hd, hc⟩
          · left; exact h
        · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
          · refine ⟨⟨dvd_rfl, hpos.ne'⟩, ?_⟩
            rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
          · exact ⟨⟨hd, hpos.ne'⟩, hc⟩
      rw [hset, Finset.sum_insert, add_comm]
      · rw [hs]; ring
      · simp [Erdos1052.properUnitaryDivisors]
    rw [← hsum, Finset.prod_one_add]
    exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
      (fun d hd => by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        exact Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hpos.ne'))
      (fun S hS => by
        rw [Finset.mem_powerset] at hS
        have h0 : (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _ (Nat.mem_primeFactors.1 (hS hp)).1.ne_zero
        have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
          rw [← Nat.prod_primeFactors_pow_factorization hpos.ne', Finset.prod_sdiff hS]
          exact Dvd.intro_left _ rfl
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨hdvd, hpos.ne'⟩, ?_⟩
        apply Nat.coprime_of_dvd
        intro p hp h1 h2
        have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
        have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
        have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
        have hfac : (∏ p ∈ S, p ^ n.factorization p).factorization p
            = if p ∈ S then n.factorization p else 0 := by
          rw [Nat.factorization_prod (fun q hq =>
            pow_ne_zero _ (Nat.mem_primeFactors.1 (hS hq)).1.ne_zero), Finsupp.finsetSum_apply]
          rw [Finset.sum_congr rfl (fun q hq => by
            rw [(Nat.mem_primeFactors.1 (hS hq)).1.factorization_pow, Finsupp.single_apply])]
          exact Finset.sum_ite_eq' S p _
        rw [hfac] at e1
        rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac] at e2
        split_ifs at e1 e2 <;> omega)
      (fun d hd => by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hpos.ne' hdvd
        have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd0)).ne'
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
        apply Finset.prod_congr rfl
        intro p hp
        have hp' := Nat.mem_primeFactors.1 hp
        have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
        have hz : (n / d).factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h
          have := Nat.dvd_gcd hp'.2.1 h
          rw [Nat.Coprime.gcd_eq_one hc] at this
          exact hp'.1.not_dvd_one this
        have h2 : n.factorization p = d.factorization p := by
          conv_lhs => rw [hnd]
          rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
        rw [h2])
      (fun S hS => by
        rw [Finset.mem_powerset] at hS
        ext q
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hq, hdvd, -⟩
          obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hdvd
          have hrP := (Nat.mem_primeFactors.1 (hS hr)).1
          rw [(Nat.prime_dvd_prime_iff_eq hq hrP).1 (hq.dvd_of_dvd_pow hqr)]
          exact hr
        · intro hq
          have hqP := Nat.mem_primeFactors.1 (hS hq)
          refine ⟨hqP.1, ?_, Finset.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _ (Nat.mem_primeFactors.1 (hS hp)).1.ne_zero⟩
          exact dvd_trans (dvd_pow_self q (by
            have := Nat.mem_primeFactors.1 (hS hq)
            exact (Nat.Prime.factorization_pos_of_dvd this.1 hpos.ne' this.2.1).ne'))
            (Finset.dvd_prod_of_mem _ hq))
      (fun d hd => by
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
        have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hpos.ne' hdvd
        have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd0)).ne'
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
        apply Finset.prod_congr rfl
        intro p hp
        have hp' := Nat.mem_primeFactors.1 hp
        have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
        have hz : (n / d).factorization p = 0 := by
          apply Nat.factorization_eq_zero_of_not_dvd
          intro h
          have := Nat.dvd_gcd hp'.2.1 h
          rw [Nat.Coprime.gcd_eq_one hc] at this
          exact hp'.1.not_dvd_one this
        have h2 : n.factorization p = d.factorization p := by
          conv_lhs => rw [hnd]
          rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
        rw [h2])
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn0⟩
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← Finset.mul_prod_erase _ _ h2mem, hf] at hprod
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ padicValNat 2 n) 2, mul_assoc, ← hsplit, ← hprod, add_comm]
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd

-- The odd part of a unitary perfect number is at least 1 + 2^a, hence 2^a <= n.
theorem pow_le_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n ≤ n := by
  by_cases ha : padicValNat 2 n = 0
  · rw [ha, pow_zero]; exact hn.2
  · have ha' : 0 < padicValNat 2 n := Nat.pos_of_ne_zero ha
    have hdvd := two_pow_add_one_dvd hn ha'
    have hpos : 0 < n / 2 ^ padicValNat 2 n := by
      apply Nat.div_pos
      · exact Nat.le_of_dvd hn.2 pow_padicValNat_dvd
      · exact Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
    have hle : 2 ^ padicValNat 2 n + 1 ≤ n / 2 ^ padicValNat 2 n :=
      Nat.le_of_dvd hpos hdvd
    have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
      (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
    have h1 : 2 ^ padicValNat 2 n * 1 ≤ 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [← hsplit] at h1
    simpa using h1

end OMA.Helpers1052R3H2R2H2R3H3R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  have h := OMA.Helpers1052R3H2R2H2R3H3R1.pow_le_of_isUnitaryPerfect hn
  have h1 : 2 ^ n.factorization 2 ≤ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact h
  have h2 : 1 ≤ 2 ^ n.factorization 2 := Nat.one_le_two_pow
  omega
