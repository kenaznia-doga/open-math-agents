import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers

theorem upc1052_formula_h2 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hn : 0 < n := h.2
  have hsum : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
    have hset : n.divisors.filter (fun d => d.Coprime (n / d))
        = insert n (Erdos1052.properUnitaryDivisors n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
        Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hd, -⟩, hc⟩
        rcases (Nat.le_of_dvd hn hd).lt_or_eq with h' | h'
        · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h'⟩, hd, hc⟩
        · left; exact h'
      · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
        · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
          rw [Nat.div_self hn]; exact Nat.coprime_one_right _
        · exact ⟨⟨hd, hn.ne'⟩, hc⟩
    rw [hset, Finset.sum_insert, add_comm]
    simp [Erdos1052.properUnitaryDivisors]
  have hprod : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          * (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
      have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun _ hp =>
          pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero)
      have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
          = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
        Nat.div_eq_of_eq_mul_left hd0 hn'.symm
      simp only [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨⟨_, hn.ne'⟩, ?_⟩, ?_⟩
      · exact Dvd.intro_left _ hn'
      · rw [hdiv]
        apply Nat.Coprime.prod_left
        intro p hp
        apply Nat.Coprime.prod_right
        intro q hq
        rw [Finset.mem_sdiff] at hq
        apply Nat.Coprime.pow
        rw [Nat.coprime_primes (Nat.mem_primeFactors.1 (hT hp)).1
          (Nat.mem_primeFactors.1 hq.1).1]
        rintro rfl
        exact hq.2 hp
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Finset.mem_powerset]
      exact Nat.primeFactors_mono hd.1.1 hn.ne'
    · intro T hT
      rw [Finset.mem_powerset] at hT
      ext p
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hdvd, -⟩
        obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
        rw [(Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.1 (hT hq)).1).1
          (hp.dvd_of_dvd_pow hpq)]
        exact hq
      · intro hp
        refine ⟨(Nat.mem_primeFactors.1 (hT hp)).1, ?_, Finset.prod_ne_zero_iff.2 fun _ hp' =>
          pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp')).1.ne_zero⟩
        exact dvd_trans (dvd_pow_self p (by
          have := Nat.mem_primeFactors.1 (hT hp)
          exact (Nat.Prime.factorization_pos_of_dvd this.1 this.2.2 this.2.1).ne'))
          (Finset.dvd_prod_of_mem _ hp)
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hdvd
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_ne_zero hd0)).ne'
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
    · intro T _
      rfl
  rw [← hprod, hsum, h.1]
  ring

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  have hf := OMA.Helpers.upc1052_formula_h2 n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra hne
  push_neg at hne
  have hpos : 0 < n.factorization 2 := hne
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.2 hpos.ne'
  rw [← Finset.mul_prod_erase _ _ h2mem] at hf
  have hn' := Nat.prod_primeFactors_pow_factorization hn0
  rw [← Finset.mul_prod_erase _ _ h2mem] at hn'
  set e := n.factorization 2 with he
  set X := 2 ^ e with hXdef
  set M := ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p with hMdef
  set D := ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) with hDdef
  have hX : 0 < X := by positivity
  have hM : 0 < M := by
    apply Nat.pos_of_ne_zero
    exact Finset.prod_ne_zero_iff.2 fun p hp =>
      pow_ne_zero _ (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1.ne_zero
  have hnn : n = X * M := by rw [← hn']
  have heq : (1 + X) * D = 2 * (X * M) := by
    rw [← hf, ← hnn]
  have hoddX : Odd (1 + X) := by
    have h1 : Even X := by
      have : Even (2 ^ e) := by
        cases e with
        | zero => exact ⟨0, by simp⟩
        | succ k => exact even_two_pow.mul_right _
      rw [hXdef]; exact this
    exact h1.add_one
  have hdvd : (1 + X) ∣ 2 * X * M := by
    rw [← heq]; exact dvd_mul_right _ _
  have hcop : Nat.Coprime (1 + X) (2 * X) := by
    rw [Nat.coprime_mul_iff_left]
    refine ⟨Nat.coprime_two_right.mpr hoddX, ?_⟩
    exact (Nat.Coprime.pow_right e).mpr (Nat.coprime_two_right.mpr hoddX)
  have hdvdM : (1 + X) ∣ M := by
    rw [mul_assoc] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd
  have hle : 1 + X ≤ M := Nat.le_of_dvd hM hdvdM
  have hD1 : 1 ≤ D := by
    apply Finset.one_le_prod
    intro p hp
    have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    have hge : 1 ≤ p ^ n.factorization p :=
      Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hpp.ne_zero)
    omega
  -- (1+X)*D = 2*X*M, so (1+X) | 2*X*M = (1+X)*D implies D relation; divide
  have hDM : D = 2 * X * M / (1 + X) := by
    rw [heq]; exact (Nat.mul_div_cancel_left _ (by omega)).symm
  -- We have M ≥ 1 + X. Also D ≥ ... Actually show 2*X < 1+X impossible since X ≥ 2
  have hX2 : 2 ≤ X := by
    rw [hXdef]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hDM2 : 2 * X * M < (1 + X) * (2 * X) := by
    have h1 : X * M < X := by
      nlinarith [hle, hX2, Nat.mul_pos hX (by omega : 0 < 1 + X)]
    nlinarith [hX]
  have hDM3 : D < 2 * X := by
    have : 2 * X * M < (1 + X) * (2 * X) := hDM2
    have hpos1 : 0 < 1 + X := by omega
    rw [heq] at this
    exact Nat.lt_of_mul_lt_mul_left this
  -- D ≥ each factor 1 + p^a; get contradiction? Not directly.
  -- Actually (1+X)*D = 2*X*M with M ≥ 1+X gives (1+X)^2 ≤ M*(1+X) ≤ ... 
  -- From heq: (1+X)*D = 2*X*M ≥ 2*X*(1+X), so D ≥ 2*X. Contradiction!
  have hge2 : 2 * X * (1 + X) ≤ 2 * X * M := Nat.mul_le_mul_left _ hle
  rw [heq] at hge2
  have hposX : 0 < 2 * X := by omega
  have : D ≥ 2 * X := Nat.le_of_mul_le_mul_left hge2 (by omega)
  omega
