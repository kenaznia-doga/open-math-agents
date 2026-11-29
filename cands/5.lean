import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.Helpers

theorem h2c1052_sum_all (n : ℕ) (hn : 0 < n) :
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

theorem h2c1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem h2c1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (h2c1052_prod_ne_zero n T hT)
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

theorem h2c1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem h2c1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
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
    refine ⟨hpP.1, ?_, h2c1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (h2c1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem h2c1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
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

theorem h2c1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact h2c1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact h2c1052_pf_prod n T hT
  · intro d hd
    exact h2c1052_right_inv n hn d hd
  · intro T _
    rfl

theorem h2c1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← h2c1052_sum_eq_prod n h.2, h2c1052_sum_all n h.2, h.1]
  ring

-- The factor 1 + 2^a is odd, so it divides the odd part n / 2^a.
theorem h2c1052_two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have hprod := h2c1052_formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr ha, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem] at hprod
  have hsplit : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) := by
    have := Nat.pow_factorization_dvd n 2
    rw [mul_comm]; exact (Nat.mul_div_cancel' this).symm
  have hdvd : 2 ^ n.factorization 2 + 1 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ n.factorization 2) 2, mul_assoc, ← hsplit, ← hprod, add_comm]
  have hodd : Odd (2 ^ n.factorization 2 + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  exact hcop.dvd_of_dvd_mul_left hdvd

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  refine ⟨1, fun n hn => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hf := OMA.Helpers.h2c1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr (by omega), hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem] at hf hnp
  -- write n = 2^a * m with a = n.factorization 2 and m the odd part
  set a := n.factorization 2 with ha
  set D := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hD
  set m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p with hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero
    (OMA.Helpers.h2c1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors))
  have hprod : (1 + 2 ^ a) * D = 2 * (2 ^ a * m) := by
    rw [hf, hnp]
  -- each factor in D is at least 1, so D ≥ 1
  have hD1 : 1 ≤ D := by
    rw [hD]
    apply Finset.one_le_prod
    intro p hp
    have := Nat.one_le_pow (n.factorization p)
      (Nat.Prime.one_le (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1)
    omega
  -- D is odd: every factor 1 + p^e with p odd is even... actually 1 + odd = even.
  -- Instead: 2^(a+1) divides 2^(a+1) * m, and (1+2^a) is odd, so (1+2^a) | m.
  have hdvd := OMA.Helpers.h2c1052_two_pow_add_one_dvd hn (by omega)
  -- 1 + 2^a ≤ m
  have hle : 1 + 2 ^ a ≤ m := Nat.le_of_dvd hm0 hdvd
  -- But also (1 + 2^a) * D = 2^(a+1) * m, so D = 2^(a+1) * m / (1 + 2^a) ≥ ...
  -- Combine: from hprod, 2^(a+1) * m = (1+2^a) * D ≥ (1+2^a) * 1 = 1+2^a.
  -- We get a contradiction differently: 2^(a+1) * m ≥ 2^(a+1) * (1+2^a).
  have hge : 2 ^ (a + 1) * (1 + 2 ^ a) ≤ 2 ^ (a + 1) * m :=
    Nat.mul_le_mul_left _ hle
  rw [pow_succ, mul_comm (2 ^ a) 2, mul_assoc] at hprod
  -- hprod : (1 + 2^a) * D = 2^a * 2 * m
  nlinarith [hprod, hD1, hge, Nat.pow_pos (by norm_num : 0 < 2) a]
