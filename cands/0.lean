import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers1052

-- The unitary divisor sum as a product, for a unitary perfect number.
theorem formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    have hset : n.divisors.filter (fun d => Nat.Coprime (n / d))
        = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
        Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hd, -⟩, hc⟩
        rcases (Nat.le_of_dvd hpos hd).lt_or_eq with hlt | heq
        · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, hlt⟩, hd, hc⟩
        · left; exact heq
      · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
        · refine ⟨⟨dvd_rfl, hn0⟩, ?_⟩
          rw [Nat.div_self hpos]; exact Nat.coprime_one_right _
        · exact ⟨⟨hd, hn0⟩, hc⟩
    rw [hset, Finset.sum_insert, h.1, add_comm]
    simp [Erdos1052.properUnitaryDivisors]
  have hprod_ne : ∀ T ⊆ n.primeFactors, (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
    fun T hT => Finset.prod_ne_zero_iff.2 fun p hp =>
      pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero
  have hmem : ∀ T ⊆ n.primeFactors,
      (∏ p ∈ T, p ^ n.factorization p) ∈
        n.divisors.filter (fun d => Nat.Coprime d (n / d)) := by
    intro T hT
    have hsplit : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
        * (∏ p ∈ T, p ^ n.factorization p) = n := by
      rw [Finset.prod_sdiff hT]
      exact (Nat.prod_primeFactors_pow_factorization hn0).symm
    have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p := Nat.pos_of_ne_zero (hprod_ne T hT)
    have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
        = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
      Nat.div_eq_of_eq_mul_left hd0 hsplit.symm
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Dvd.intro_left _ hsplit, hn0⟩, ?_⟩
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
  have hpf : ∀ T ⊆ n.primeFactors, (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
    intro T hT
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
      have hne : n.factorization p ≠ 0 :=
        (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
      exact ⟨hpP.1, dvd_trans (dvd_pow_self p hne) (Finset.dvd_prod_of_mem _ hp),
        hprod_ne T hT⟩
  have hinv : ∀ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)),
      ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
    have hd0 : d ≠ 0 := ne_of_dvd_ne_zero hn0 hdvd
    have hq0 : n / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero hd0)).ne'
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
    rw [h2]
  have hsub : ∀ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)),
      d.primeFactors ⊆ n.primeFactors := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    exact Nat.primeFactors_mono hd.1.1 hn0
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun T => ∏ p ∈ T, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (hsub d hd))
    (fun T hT => hmem T (Finset.mem_powerset.mp hT))
    (fun d hd => (hinv d hd).symm)
    (fun T hT => hpf T (Finset.mem_powerset.mp hT))
    (fun d hd => hinv d hd)).symm

-- Each odd prime power contributes a factor 2 to 1 + p^e.
theorem two_dvd (n p : ℕ) (hp : p ∈ n.primeFactors.erase 2) :
    2 ∣ 1 + p ^ n.factorization p := by
  rw [Finset.mem_erase] at hp
  have hpp := (Nat.mem_primeFactors.1 hp.2).1
  have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp.1).pow
  have := Nat.odd_iff.1 hodd
  omega

end OMA.Helpers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  have hf := OMA.Helpers1052.formula n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra hlt
  push_neg at hlt
  -- factorization 2 = 0, so n is odd; then 2 is not a prime factor
  have h2not : 2 ∉ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    have h1 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).1 hdvd
    omega
  -- the product over all prime factors equals 2*n, but all factors are odd
  have hprod_odd : Odd (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) := by
    apply Finset.prod_induction
    · exact odd_one
    · exact fun a b ha hb => ha.mul hb
    · intro p hp
      have hpp := (Nat.mem_primeFactors.1 hp).1
      have hne : p ≠ 2 := by rintro rfl; exact h2not hp
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hne).pow
      exact hodd.add_one
  rw [hf] at hprod_odd
  -- 2 * n is even, contradiction
  have heven : Even (2 * n) := ⟨n, rfl⟩
  exact (Nat.not_even_iff_odd.2 hprod_odd) heven
