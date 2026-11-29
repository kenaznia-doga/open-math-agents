import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers

theorem h2_1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem h2_1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (h2_1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hd0.ne'⟩, ?_⟩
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

theorem h2_1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem h2_1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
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
    refine ⟨hpP.1, ?_, h2_1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (h2_1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem h2_1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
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

theorem h2_1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact h2_1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact h2_1052_pf_prod n T hT
  · intro d hd
    exact h2_1052_right_inv n hn d hd
  · intro T _
    rfl

theorem h2_1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hpos hd).lt_or_eq with hh | hh
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hh⟩, hd, hc⟩
      · left; exact hh
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hpos.ne'⟩, ?_⟩
        rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hpos.ne'⟩, hc⟩
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d = 2 * n := by
    rw [hset, Finset.sum_insert (by simp [Erdos1052.properUnitaryDivisors]), hs]
    ring
  rw [← h2_1052_sum_eq_prod n hpos, hsum]

theorem h2_1052_main : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  by_contra hlt
  push_neg at hlt
  have hf := h2_1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h
    have : n.factorization 2 = 0 := by
      by_contra hc
      exact h (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 hc)
    omega
  rw [← Finset.mul_prod_erase _ _ h2mem] at hf hnp
  have hdvd : 2 ^ (n.factorization 2) + 1 ∣ n / 2 ^ n.factorization 2 := by
    set D := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hD
    set m := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p with hm
    set X := 2 ^ n.factorization 2 with hX
    have hm0 : 0 < m := Nat.pos_of_ne_zero
      (h2_1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors))
    have hsplit : n = X * m := by
      rw [hX, hm, ← Finset.prod_erase_mul _ _ h2mem]
      exact hnp.symm
    have hprod : (1 + X) * D = 2 * (X * m) := by rw [← hf, hsplit]
    have hdvd' : (X + 1) ∣ 2 * (X * m) := ⟨D, by rw [hprod]; ring⟩
    have hodd : Odd (X + 1) := by
      have : Even X := by
        rw [hX]
        exact Even.pow_of_ne_zero (by decide) (by omega)
      exact this.add_one
    have hcop : Nat.Coprime (X + 1) 2 := (Nat.coprime_two_right).mpr hodd
    have hdvd2 : (X + 1) ∣ X * m := (Nat.Coprime.dvd_of_dvd_mul_left hcop) ?_
    · rw [hsplit]
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))) ?_
    · rw [mul_comm]; exact hdvd'
    · convert hdvd2 using 2
      rw [hsplit]
  have hX : 2 ^ (n.factorization 2) ≤ n := by
    rw [hsplit]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (h2_1052_prod_ne_zero n _ (Finset.erase_subset 2 n.primeFactors)))
  have hle : 2 ^ (n.factorization 2) + 1 ≤ n / 2 ^ n.factorization 2 := Nat.le_of_dvd ?_ hdvd
  · have hpos : 0 < 2 ^ n.factorization 2 := pow_pos (by norm_num) _
    have hdiv := Nat.div_mul_cancel (Nat.pow_dvd_of_le_factorization ?_)
    omega
  · rw [hsplit]
    have : 0 < 2 ^ n.factorization 2 + 1 := by positivity
    exact Nat.div_pos (Nat.le_of_dvd (by positivity) hdvd) this

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 :=
  OMA.Helpers.h2_1052_main
