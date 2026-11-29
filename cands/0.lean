import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H3.R3.H2
-- Credit: @dogaozden (reusing the unitary-divisor product lemmas of @adammcarter / @mijuny, proofs/Erdos1052.erdos_1052.R2.H1.R3.H1.R1.H1.lean)
-- Part 1: every summand is at least 1, and at least 2 on the special primes. Part 2: the odd parts of
-- 1+p (p in S) divide prod (1+p), which divides 2^(a+1) times the odd number prod_R q^e * prod_S p.

namespace AuxC1052S

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end AuxC1052S

namespace AuxC1052S

theorem split_prod (n : ℕ) (h2 : 2 ∈ n.primeFactors) (f : ℕ → ℕ) :
    ∏ p ∈ n.primeFactors, f p =
      f 2 * ((∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p)) := by
  rw [← Finset.mul_prod_erase _ f h2]
  congr 1
  rw [mul_comm, ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
    (fun p => n.factorization p = 1)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto

end AuxC1052S

open AuxC1052S in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R1_H3_R3.H2 := by
  intro n hn S R ha hsum hR1 hS1 hR2
  refine ⟨?_, ?_⟩
  · have hRs : R.card + (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card ≤
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
      have e1 : (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card =
          ∑ q ∈ R, (if q % 4 = 3 ∧ Odd (n.factorization q) then 1 else 0) := Finset.card_filter _ _
      have e2 : R.card = ∑ q ∈ R, 1 := Finset.card_eq_sum_ones R
      rw [e1, e2, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q hq
      have h1 := hR1 q hq
      by_cases hc : q % 4 = 3 ∧ Odd (n.factorization q)
      · rw [if_pos hc]; have := hR2 q hq hc.1 hc.2; omega
      · rw [if_neg hc]; omega
    have hSs : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := by
      have e3 : S.card = ∑ p ∈ S, 1 := Finset.card_eq_sum_ones S
      rw [e3]
      exact Finset.sum_le_sum (fun p hp => hS1 p hp)
    omega
  · have hn0 : n ≠ 0 := hn.2.ne'
    have h2 : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_two, ?_, hn0⟩
      exact Nat.dvd_of_factorization_pos (by omega)
    have hprod := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hn0
    rw [split_prod n h2] at hprod hself
    have hSe : ∀ p ∈ S, n.factorization p = 1 := fun p hp => (Finset.mem_filter.mp hp).2.2
    have hS1' : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
      Finset.prod_congr rfl (fun p hp => by rw [hSe p hp, pow_one])
    have hS2' : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p :=
      Finset.prod_congr rfl (fun p hp => by rw [hSe p hp, pow_one])
    change (1 + 2 ^ n.factorization 2) * ((∏ q ∈ R, (1 + q ^ n.factorization q)) *
        (∏ p ∈ S, (1 + p ^ n.factorization p))) = 2 * n at hprod
    change 2 ^ n.factorization 2 * ((∏ q ∈ R, q ^ n.factorization q) *
        (∏ p ∈ S, p ^ n.factorization p)) = n at hself
    rw [hS1'] at hprod
    rw [hS2'] at hself
    set X := (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) with hX
    have hD1 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ ∏ p ∈ S, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1 + p) 2)
    have hD2 : (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ 2 ^ (n.factorization 2 + 1) * X := by
      have e : 2 ^ (n.factorization 2 + 1) * X = (1 + 2 ^ n.factorization 2) *
          ((∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p))) := by
        calc 2 ^ (n.factorization 2 + 1) * X = 2 * (2 ^ n.factorization 2 * X) := by ring
          _ = 2 * n := by rw [hself]
          _ = _ := hprod.symm
      rw [e]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hD1 _) _
    have hcop : Nat.Coprime (2 ^ (n.factorization 2 + 1)) (∏ p ∈ S, ordCompl[2] (1 + p)) := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro p _
      exact Nat.coprime_ordCompl Nat.prime_two (by omega)
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop.symm hD2
