import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1
import Mathlib

namespace OMA.Helpers

theorem upv1052_sum_all (n : ℕ) (hn : 0 < n) :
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

theorem upv1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upv1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upv1052_prod_ne_zero n T hT)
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

theorem upv1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upv1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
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
    refine ⟨hpP.1, ?_, upv1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upv1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upv1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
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

theorem upv1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upv1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upv1052_pf_prod n T hT
  · intro d hd
    exact upv1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upv1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upv1052_sum_eq_prod n h.2, upv1052_sum_all n h.2, h.1]
  ring

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R1.H2 := by
  refine ⟨0, fun n hn => ?_⟩
  have hf := OMA.Helpers.upv1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  by_contra hlt
  push_neg at hlt
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h
    have : n.factorization 2 = 0 := by
      by_contra h'
      exact h (Nat.support_factorization n ▸ Finsupp.mem_support_iff.2 h')
    omega
  have h2dvd : 2 ^ n.factorization 2 ∣ n := by
    rw [← hnp]
    exact Finset.dvd_prod_of_mem _ h2mem
  have hpos : 0 < n := hn.2
  have hge : 2 ^ n.factorization 2 ≤ n := Nat.le_of_dvd hpos h2dvd
  have h2pow : 2 ^ 1 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hlt
  have htwo : 2 ∣ n := by
    have := dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ n.factorization 2)) h2dvd
    simpa using this
  have hodd : Odd (n / 2 ^ n.factorization 2) := by
    rw [Nat.odd_iff]
    have hq : n / 2 ^ n.factorization 2 ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos h2dvd) (Nat.pos_of_ne_zero (by positivity))).ne'
    have hfac : (n / 2 ^ n.factorization 2).factorization 2 = 0 := by
      rw [Nat.factorization_div h2dvd, Finsupp.tsub_apply]
      simp
    by_contra hc
    have : 2 ∣ n / 2 ^ n.factorization 2 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hq).mp this
    omega
  have h2mem' : 2 ∈ n.primeFactors := h2mem
  rw [← Finset.mul_prod_erase _ _ h2mem'] at hf hnp
  have hsplit : n = 2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2) :=
    (Nat.mul_div_cancel' h2dvd).symm
  have hDpos : 0 < ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
    have := this.pos
    have : 0 < p ^ n.factorization p := pow_pos (by omega) _
    omega
  have hDge : 1 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := hDpos
  have hX : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [hf]
    exact Finset.dvd_prod_of_mem _ h2mem'
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ n.factorization 2) := by
    have : Nat.Coprime (2 ^ n.factorization 2 + 1) 2 := by
      rw [Nat.coprime_comm]
      exact Nat.coprime_two_right.mpr (by
        rw [Nat.odd_iff]
        have : 2 ^ n.factorization 2 % 2 = 0 := by
          rw [Nat.pow_mod]
          simp
        omega)
    exact Nat.Coprime.pow_right _ this
  have hdvd2 : 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
    have h1 : 2 ^ n.factorization 2 + 1 ∣ 2 * n := hX
    rw [hsplit] at h1
    rw [show 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2))
        = (2 ^ n.factorization 2) * (2 * (n / 2 ^ n.factorization 2)) by ring] at h1
    exact hcop.dvd_of_dvd_mul_left h1
  have hle : 2 ^ n.factorization 2 + 1 ≤ n / 2 ^ n.factorization 2 :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (by
      intro h
      have := Nat.div_eq_zero_iff.mp h
      omega)) hdvd2
  have hqodd := hodd
  have hqpos : 0 < n / 2 ^ n.factorization 2 := Nat.pos_of_ne_zero (by
    intro h
    have := Nat.div_eq_zero_iff.mp h
    omega)
  have hq1 : 1 < n / 2 ^ n.factorization 2 := by omega
  have hq2 : 3 ≤ n / 2 ^ n.factorization 2 := by
    rcases Nat.lt_or_ge (n / 2 ^ n.factorization 2) 3 with h | h
    · interval_cases (n / 2 ^ n.factorization 2)
      · omega
      · omega
    · exact h
  have hDge2 : 2 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    by_contra h
    push_neg at h
    have : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 1 := by omega
    rw [this] at hf
    rw [mul_one] at hf
    have : 2 ^ n.factorization 2 + 1 = 2 * n := by omega
    have := Nat.le_of_dvd (by positivity) (by rw [← hsplit]; exact hdvd2)
    omega
  have hXge : 2 ^ n.factorization 2 + 1 ≥ 3 := by
    have : 2 ^ 1 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  have hprod : 2 * n = (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [hf]; ring
  rw [hsplit] at hprod
  have hqeq : n / 2 ^ n.factorization 2 =
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) / 2 := by
    have h2 : 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) =
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := hprod
    have hXodd : Odd (1 + 2 ^ n.factorization 2) := by
      rw [Nat.odd_iff]
      have : 2 ^ n.factorization 2 % 2 = 0 := by rw [Nat.pow_mod]; simp
      omega
    have hDodd : Odd (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
      apply Finset.prod_induction
      · exact odd_one
      · intro a b ha hb
        exact ha.mul hb
      · intro p hp
        have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
        have hne : p ≠ 2 := Finset.ne_of_mem_erase hp
        have hoddp := hpp.odd_of_ne_two hne
        have : Odd (p ^ n.factorization p) := hoddp.pow
        exact this.add_one
    have hRodd : Odd ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := hXodd.mul hDodd
    have h2dvd' : 2 ∣ (1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← h2]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
    have h2dvd'' : 2 ∣ 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := dvd_mul_right 2 _
    have : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)
        = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := h2.symm
    omega
  -- final contradiction via size
  have hX2 : 2 ^ n.factorization 2 + 1 ≥ 3 := hXge
  have hD2 : 2 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := hDge2
  have hqeq2 : 2 * (n / 2 ^ n.factorization 2) =
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
    have h2 : 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) =
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := hprod
    nlinarith [h2]
  have hqeq3 : n / 2 ^ n.factorization 2 =
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) / 2 := by
    omega
  -- Use divisibility: (2^a+1) divides q, and q = (2^a+1)*D/2, so D/2 is integer and D even.
  have hDdvd : 2 ^ n.factorization 2 + 1 ∣
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
    rw [← hqeq2]
    exact dvd_mul_of_dvd_right hdvd2 2
  have hDdvd2 : 2 ^ n.factorization 2 + 1 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    have hcop2 : Nat.Coprime (2 ^ n.factorization 2 + 1) (1 + 2 ^ n.factorization 2) := by
      rw [show 1 + 2 ^ n.factorization 2 = 2 ^ n.factorization 2 + 1 by ring]
      exact Nat.coprime_refl _
    exact hcop2.dvd_of_dvd_mul_left hDdvd
  -- But each factor 1 + p^e is coprime to 2^a+1? Not necessarily. Instead bound.
  have hDle : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≤
      ∏ p ∈ n.primeFactors.erase 2, (2 * p ^ n.factorization p) := by
    apply Finset.prod_le_prod
    · intro p hp
      have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
      have : 0 < p ^ n.factorization p := pow_pos (by omega) _
      omega
    · intro p hp
      have := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
      have h2p : 2 ≤ p := this.two_le
      have : 0 < p ^ n.factorization p := pow_pos (by omega) _
      nlinarith
  have hDle2 : ∏ p ∈ n.primeFactors.erase 2, (2 * p ^ n.factorization p) =
      2 ^ (n.primeFactors.erase 2).card *
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hm : ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n / 2 ^ n.factorization 2 := by
    rw [← hsplit]
    rw [← Finset.prod_erase_mul _ _ h2mem']
    rw [Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ n.factorization 2)]
  rw [hm] at hDle2
  rw [hDle2] at hDle
  -- So 2^a+1 divides D ≤ 2^k * q where q = n/2^a and 2^a+1 | q.
  -- Then D ≤ 2^k * q and 2^a+1 | D, so 2^a+1 ≤ 2^k * q. Also 2^a+1 | q.
  -- We get q ≥ 2^a+1 and D ≥ 2^a+1, but D ≤ 2^k q. Not immediately contradictory.
  -- Use the product formula more carefully: 2n = (1+2^a) D and n = 2^a q.
  -- So 2^(a+1) q = (1+2^a) D. Since 2^a+1 | q, write q = (2^a+1) t.
  -- Then 2^(a+1)(2^a+1) t = (1+2^a) D, so D = 2^(a+1) t.
  -- Thus D is divisible by 2^(a+1), hence D ≥ 2^(a+1) (if t ≥ 1).
  -- But D = ∏(1+p^e) and each 1+p^e is odd, so D is odd. Contradiction with 2 | D.
  obtain ⟨t, ht⟩ := hdvd2
  have htpos : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht
      omega
    · exact h
  have hDt : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 ^ (n.factorization 2 + 1) * t := by
    have h2 : 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) =
        (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := hprod
    rw [ht] at h2
    rw [show 2 * (2 ^ n.factorization 2 * ((2 ^ n.factorization 2 + 1) * t))
        = (2 ^ n.factorization 2 + 1) * (2 ^ (n.factorization 2 + 1) * t) by
      rw [pow_succ]; ring] at h2
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
  have hDodd : Odd (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
    apply Finset.prod_induction
    · exact odd_one
    · intro a b ha hb
      exact ha.mul hb
    · intro p hp
      have hpp := (Nat.mem_primeFactors.1 (Finset.mem_of_mem_erase hp)).1
      have hne : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hoddp := hpp.odd_of_ne_two hne
      exact hoddp.pow.add_one
  rw [hDt] at hDodd
  have : Even (2 ^ (n.factorization 2 + 1) * t) := by
    rw [show 2 ^ (n.factorization 2 + 1) = 2 * 2 ^ n.factorization 2 by rw [pow_succ]; ring]
    exact even_two.mul_left _
  exact hDodd.not_even this
