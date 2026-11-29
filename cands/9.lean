import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.Helpers1052

theorem h2_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  have hpos := h.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
    have hset : n.divisors.filter (fun d => Nat.Coprime d (n / d))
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
    rw [hset, Finset.sum_insert, add_comm]
    simp [Erdos1052.properUnitaryDivisors]
  have hprod : ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [Finset.prod_one_add]
    symm
    apply Finset.sum_nbij'
      (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
    · intro T hT
      rw [Finset.mem_powerset] at hT
      have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
          * (∏ p ∈ T, p ^ n.factorization p) = n := by
        rw [Finset.prod_sdiff hT]
        exact (Nat.prod_primeFactors_pow_factorization hn0).symm
      have hd0 : (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun _ hp =>
          pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero
      have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
          = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
        exact Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hd0) hn'.symm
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
        rw [← (Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
        exact hq
      · intro hp
        have hpP := Nat.mem_primeFactors.1 (hT hp)
        have hfn : n.factorization p ≠ 0 :=
          (Nat.Prime.factorization_pos_of_dvd hpP.1 hpP.2.2 hpP.2.1).ne'
        refine ⟨hpP.1, ?_, _⟩
        · exact dvd_trans (dvd_pow_self p hfn) (Finset.dvd_prod_of_mem _ hp)
        · exact Finset.prod_ne_zero_iff.2 fun _ hq =>
            pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hq)).1.ne_zero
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
  rw [← hprod, hsum, h.1]
  ring

theorem h2_two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have hprod := h2_formula n hn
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

end OMA.Helpers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  by_contra h
  rw [not_le, Nat.lt_one_iff] at h
  have hpos : 0 < n := hn.2
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hf] at h
  have ha : 0 < padicValNat 2 n := Nat.pos_of_ne_zero h
  have hdvd := OMA.Helpers1052.h2_two_pow_add_one_dvd hn ha
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hge : 3 ≤ 2 ^ padicValNat 2 n + 1 := by
    have : 2 ≤ 2 ^ padicValNat 2 n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by norm_num) ha
    omega
  have hdvd2 : 2 ^ padicValNat 2 n + 1 ∣ n := by
    refine dvd_trans hdvd (Nat.div_dvd_of_dvd ?_)
    exact pow_padicValNat_dvd
  have hle : 2 ^ padicValNat 2 n + 1 ≤ n := Nat.le_of_dvd hpos hdvd2
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hqpos : 0 < n / 2 ^ padicValNat 2 n := by
    apply Nat.div_pos _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num)))
    exact Nat.le_of_dvd hpos pow_padicValNat_dvd
  have hqn : n / 2 ^ padicValNat 2 n ≠ 0 := hqpos.ne'
  have hle2 : 2 ^ padicValNat 2 n + 1 ≤ n / 2 ^ padicValNat 2 n :=
    Nat.le_of_dvd hqpos hdvd
  have hp : 2 ^ padicValNat 2 n ≤ n :=
    Nat.le_of_dvd hpos pow_padicValNat_dvd
  nlinarith [hsplit, hle2, hge, hp]
