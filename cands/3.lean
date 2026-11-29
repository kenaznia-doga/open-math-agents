import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1
import Mathlib

namespace OMA.Helpers

theorem z1052_two_pow_add_one_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha : 0 < padicValNat 2 n := Nat.pos_of_dvd_of_pos h2 hn.2
  have hformula : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    have hsum1 : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
        = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
      have hset : n.divisors.filter (fun d => d.Coprime (n / d))
          = insert n (Erdos1052.properUnitaryDivisors n) := by
        ext d
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
          Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hd, -⟩, hc⟩
          rcases (Nat.le_of_dvd hn.2 hd).lt_or_eq with h | h
          · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.2, h⟩, hd, hc⟩
          · left; exact h
        · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
          · refine ⟨⟨dvd_rfl, hn.2.ne'⟩, ?_⟩
            rw [Nat.div_self hn.2]; exact Nat.coprime_one_right _
          · exact ⟨⟨hd, hn.2.ne'⟩, hc⟩
      rw [hset, Finset.sum_insert, add_comm]
      simp [Erdos1052.properUnitaryDivisors]
    have hprod : ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
        = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [Finset.prod_one_add]
      symm
      apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
      · intro T hT
        rw [Finset.mem_powerset] at hT
        have hsub : (∏ p ∈ T, p ^ n.factorization p) ∣ n := by
          rw [← Nat.prod_primeFactors_pow_factorization hn0.ne']
          exact Finset.prod_dvd_prod_of_subset _ _ _ hT
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨hsub, hn0⟩, ?_⟩
        have hne : (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero
        rw [Nat.coprime_iff_gcd_eq_one]
        apply Nat.coprime_of_dvd
        intro r hr h1 h2
        have e1 : r.factorization 1 = 0 := by simp [Nat.factorization_one]
        by_contra hrne
        have hr0 : r ≠ 0 := by
          rintro rfl; exact (Nat.Prime.ne_zero hr) (zero_dvd_iff.mp h1)
        have hle1 : 1 ≤ (∏ p ∈ T, p ^ n.factorization p).factorization r :=
          (hr.dvd_iff_one_le_factorization hne).mp h1
        have hle2 : 1 ≤ (n / (∏ p ∈ T, p ^ n.factorization p)).factorization r :=
          (hr.dvd_iff_one_le_factorization
            (Nat.div_pos (Nat.le_of_dvd hn.2 hsub) (Nat.pos_of_ne_zero hne)).ne').mp h2
        have hfac : (∏ p ∈ T, p ^ n.factorization p).factorization r
            = if r ∈ T then n.factorization r else 0 := by
          rw [Nat.factorization_prod (fun p hp =>
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero)]
          rw [Finsupp.finsetSum_apply]
          rw [Finset.sum_congr rfl (fun p hp => by
            rw [(Nat.prime_of_mem_primeFactors (hT hp)).factorization_pow, Finsupp.single_apply])]
          exact Finset.sum_ite_eq' T r _
        rw [hfac] at hle1
        rw [Nat.factorization_div hsub, Finsupp.tsub_apply, hfac] at hle2
        split_ifs at hle1 hle2 <;> omega
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        rw [Finset.mem_powerset]
        exact Nat.primeFactors_mono hd.1.1 hn0
      · intro T hT
        rw [Finset.mem_powerset] at hT
        ext r
        rw [Nat.mem_primeFactors]
        constructor
        · rintro ⟨hr, hdvd, -⟩
          obtain ⟨p, hp, hpr⟩ := (Prime.dvd_finsetProd_iff hr.prime _).1 hdvd
          have hpp := (Nat.mem_primeFactors.1 (hT hp)).1
          rw [(Nat.prime_dvd_prime_iff_eq hr hpp).1 (hr.dvd_of_dvd_pow hpr)]
          exact hp
        · intro hr
          have hpp := Nat.mem_primeFactors.1 (hT hr)
          refine ⟨hpp.1, ?_, Finset.prod_ne_zero_iff.mpr fun p hp =>
            pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hp)).ne_zero⟩
          have hfn : n.factorization r ≠ 0 :=
            (hpp.1.factorization_pos_of_dvd hn0 hpp.2.1).ne'
          exact dvd_trans (dvd_pow_self r hfn) (Finset.dvd_prod_of_mem _ hr)
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, -⟩, hc⟩ := hd
        have hd0 : d ≠ 0 := ne_dvd_ne_zero hn0 ⟨hdvd, hc.one_left ▸ Nat.coprime_iff_gcd_eq_one ▸ rfl⟩
        have hd0' : d ≠ 0 := by
          rintro rfl; exact hn0 (zero_dvd_iff.mp hdvd)
        have hq0 : n / d ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd hn.2 hdvd) (Nat.pos_of_ne_zero hd0')).ne'
        conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0']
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
        have h2' : n.factorization p = d.factorization p := by
          conv_lhs => rw [hnd]
          rw [Nat.factorization_mul hd0' hq0, Finsupp.add_apply, hz, add_zero]
        rw [h2']
      · intro T _
        rfl
    rw [hprod, hsum1]
    rw [hn.1]; ring
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, hf2] at hformula
  have hsplit : n = 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) :=
    (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    rw [pow_succ, mul_comm (2 ^ padicValNat 2 n) 2, mul_assoc, ← hsplit, ← hformula, add_comm]
  have hodd : Odd (2 ^ padicValNat 2 n + 1) :=
    (Nat.even_pow.mpr ⟨even_two, ha.ne'⟩).add_one
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.mpr hodd)
  have := hcop.dvd_of_dvd_mul_left hdvd
  rwa [hf2] at this

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  by_contra hc
  push_neg at hc
  have h2 : 2 ∣ n := by
    have hn0 : n ≠ 0 := hn.2.ne'
    by_contra h
    have : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hdvd := OMA.Helpers.z1052_two_pow_add_one_dvd hn h2
  have hge : 2 ^ n.factorization 2 + 1 ≤ n / 2 ^ n.factorization 2 := by
    have hpos : 0 < n / 2 ^ n.factorization 2 := by
      have h1 : 2 ^ n.factorization 2 ∣ n := pow_padicValNat_dvd
      exact Nat.div_pos (Nat.le_of_dvd hn.2 (by rwa [Nat.factorization_def n Nat.prime_two] at h1))
        (pow_pos (by norm_num) _)
    exact Nat.le_of_dvd hpos hdvd
  have hsplit : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) :=
    (Nat.mul_div_cancel' (by rwa [Nat.factorization_def n Nat.prime_two] at pow_padicValNat_dvd)).symm
  have hpow : 2 ^ n.factorization 2 ≥ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith [hge, hsplit, hpow, Nat.pos_of_ne_zero hn.2.ne']
