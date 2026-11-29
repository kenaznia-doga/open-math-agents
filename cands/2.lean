import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.Helpers

theorem h2_1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos : 0 < n := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  -- unitary divisor sum equals product
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hprod0 : (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun p hp =>
          pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero
      have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          * (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p := Nat.pos_of_ne_zero hprod0
      have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
          = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hd0 hn'.symm
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Dvd.intro_left _ hn', hn0⟩, ?_⟩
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
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono hd.1.1 hn0
    · intro T hT
      rw [Finset.mem_powerset] at hT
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
        refine ⟨hpP.1, ?_, Finset.prod_ne_zero_iff.2 fun p hp =>
          pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero⟩
        exact dvd_trans (dvd_pow_self p (by
          have := Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1
          omega)) (Finset.dvd_prod_of_mem _ hp)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
      have hq0 : n / d ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd0)).ne'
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
  -- sum over all unitary divisors = proper sum + n = 2n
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
      · refine ⟨⟨dvd_rfl, hn0⟩, ?_⟩
        rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn0⟩, hc⟩
  have hsum2 : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
    rw [hset, Finset.sum_insert]
    · ring
    · simp [Erdos1052.properUnitaryDivisors]
  rw [← hsum, hsum2, h.1]
  ring

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  have hf := OMA.Helpers.h2_1052_formula n hn
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hnp := Nat.prod_primeFactors_pow_factorization hn0
  by_contra hlt
  push_neg at hlt
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 (by omega)
  rw [← Finset.mul_prod_erase _ _ h2mem] at hf hnp
  have hD : 0 < ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    have := this.pos
    positivity
  have hm : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    exact pow_pos this.pos _
  have hX : 0 < 2 ^ n.factorization 2 := pow_pos (by norm_num) _
  -- from hf: (1 + X) * D = 2 * (X * m)
  have hkey : (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p))
      = 2 * (2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) := by
    rw [hf, hnp]; ring
  -- D >= 1, so 1 + X <= 2 * X * m
  have hD1 : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.one_le_prod
    intro p hp
    have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    have := this.pos
    have : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ this
    omega
  -- m >= 1
  have hm1 : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    apply Finset.one_le_prod
    intro p hp
    have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    exact Nat.one_le_pow _ _ this.pos
  -- each factor 1 + p^e is odd (p odd), so D is odd
  have hDodd : Odd (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
    apply Finset.prod_induction
    · exact odd_one
    · intro a b ha hb
      exact ha.mul hb
    · intro p hp
      have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
      have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hodd := hpp.odd_of_ne_two hp2
      exact hodd.pow.add_one
  -- 1 + X is odd
  have hXodd : Odd (1 + 2 ^ n.factorization 2) := by
    have : Even (2 ^ n.factorization 2) := by
      rcases Nat.eq_zero_or_pos (n.factorization 2) with h | h
      · rw [h]; simp
      · exact even_pow.mpr ⟨even_two, h.ne'⟩
    exact this.add_odd odd_one
  -- product of two odds is odd, equals 2 * (X * m), contradiction since X*m > 0
  have hodd := hXodd.mul hDodd
  rw [hkey] at hodd
  have : Even (2 * (2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p)) :=
    even_two_mul _
  rw [Nat.odd_iff] at hodd
  omega
