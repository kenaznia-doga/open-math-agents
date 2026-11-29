import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers

theorem upc1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upc1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upc1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upc1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upc1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upc1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upc1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upc1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upc1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upc1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upc1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upc1052_pf_prod n T hT
  · intro d hd
    exact upc1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upc1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upc1052_sum_eq_prod n h.2, upc1052_sum_all n h.2, h.1]
  ring

theorem upc1052_two_dvd (n p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ n.factorization p := by
  have hpp := (Nat.mem_primeFactors.1 hp).1
  have hodd := hpp.odd_of_ne_two hp2
  have hodd' : Odd (p ^ n.factorization p) := hodd.pow
  obtain ⟨k, hk⟩ := hodd'
  rw [hk]
  omega

theorem upc1052_prod_odd_dvd (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  exact upc1052_two_dvd n p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)

theorem upc1052_main : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  refine ⟨5, fun n hn => ?_⟩
  have hf := upc1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2] at hf
    have hdvd := upc1052_prod_odd_dvd n hn
    have hdvd2 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
      rw [← hf]; exact hdvd
    have h2n : 2 * n ≠ 0 := by positivity
    have hv := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two h2n).1 hdvd2
    rw [Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at hv
    by_contra hlt
    have hge : 6 ≤ n.factorization 2 := by omega
    have hcard : 6 ≤ (n.primeFactors.erase 2).card := by omega
    have hpow : 2 ^ 6 ≤ 2 ^ (n.primeFactors.erase 2).card := Nat.pow_le_pow_right (by norm_num) hcard
    have hprod : 2 ^ 6 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      le_trans hpow (Nat.le_of_dvd (Nat.pos_of_ne_zero (upc1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors))) hdvd)
    rw [← Finset.mul_prod_erase _ _ h2] at hf
    have hX : 2 ^ 6 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hge
    nlinarith [hf, hprod, hX, Nat.pos_of_ne_zero (upc1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors))]
  · have : n.factorization 2 = 0 := by
      by_contra h
      exact h2 (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h)
    omega

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 :=
  OMA.Helpers.upc1052_main
