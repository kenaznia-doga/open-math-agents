import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro c hc hsq hcard hlt
  refine ⟨(∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) + 2 * c, ?_⟩
  intro a S b u ha hScard hSsub hSprime heq p hpS hp3 hp24 hpdvd hpprod hr
  dsimp only at heq
  obtain ⟨hpprime, hpb⟩ := hSprime p hpS
  have hpIcc := hSsub hpS
  rw [Finset.mem_Icc] at hpIcc
  obtain ⟨hp3le, hpu⟩ := hpIcc
  have h1p : 0 < 1 + p := by omega
  have hlog : (1 + p).factorization 2 ≤ 1 + p := by
    calc (1 + p).factorization 2 ≤ (1 + p).factorization 2 * 2 ^ ((1+p).factorization 2) := by
          have : 0 < 2 ^ ((1+p).factorization 2) := pow_pos (by norm_num) _
          nlinarith
      _ = Nat.ordProj (1+p) 2 := (Nat.ordProj_def (1+p) 2).symm
      _ ≤ 1 + p := Nat.ordProj_dvd (1+p) 2 |>.le
  have ha0 : a ≠ 0 := by omega
  have h2c : ¬ 2 ∣ c := by
    rintro ⟨k, rfl⟩
    exact (Nat.not_odd_iff_even.mpr (even_two_mul k)) hc
  have hcop : Nat.Coprime (2^a) c := Nat.Coprime.pow_left a (Nat.coprime_two_left.mpr hc)
  have hf : (2^a*c).factorization = (2^a).factorization + c.factorization :=
    Nat.factorization_mul_of_coprime hcop
  have hsplit : u = (1 + 2^a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    dsimp only
    rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors,
      Nat.primeFactors_prime_pow ha0 Nat.prime_two, Finset.prod_singleton]
    congr 1
    · rw [hf, Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd h2c, add_zero, add_comm]
    · apply Finset.prod_congr rfl
      intro q hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqc : q ∣ c := Nat.dvd_of_mem_primeFactors hq
      have hq2 : ¬ q ∣ 2^a := by
        intro h
        have h' : q ∣ 2 := hqp.dvd_of_dvd_pow h
        have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h'
        exact h2c (this ▸ hqc)
      rw [hf, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hq2, zero_add]
  have hP : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos (fun q _ => by positivity)
  have hPge : 5 ^ 2 ≤ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    have hfac : ∀ q ∈ c.primeFactors, 5 ≤ 1 + q ^ c.factorization q := by
      intro q hq
      have h2 : 2 ≤ c.factorization q := hsq q hq
      have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
      have : 4 ≤ q ^ c.factorization q := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ q ^ c.factorization q := Nat.pow_le_pow hq2 h2
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < c.primeFactors.card)
    have hxy' : x ≠ y := by rintro rfl; exact hxy rfl
    have hsplit2 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
        = (1 + x ^ c.factorization x) * (1 + y ^ c.factorization y)
          * ∏ q ∈ (c.primeFactors.erase x).erase y, (1 + q ^ c.factorization q) := by
      rw [← Finset.mul_prod_erase c.primeFactors _ hx,
        ← Finset.mul_prod_erase (c.primeFactors.erase x) _ (Finset.mem_erase.mpr ⟨hxy', hy⟩)]
      ring
    rw [hsplit2]
    have h1 : 5 ≤ 1 + x ^ c.factorization x := hfac x hx
    have h2 : 5 ≤ 1 + y ^ c.factorization y := hfac y hy
    have h3 : 1 ≤ ∏ q ∈ (c.primeFactors.erase x).erase y, (1 + q ^ c.factorization q) :=
      Finset.one_le_prod (fun q _ => by positivity)
    nlinarith
  have hub : u ≤ (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) + 2 * c := by
    rw [hsplit]
    have h2a : 2 ^ a ≤ 2 * c := by
      by_contra hcon
      push_neg at hcon
      have : (1 + 2^a) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q))
          ≥ 2^a * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
        nlinarith [hP]
      nlinarith [hlt, hPge]
    nlinarith [hP, h2a, Nat.zero_le (2^a * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)))]
  calc (1 + p).factorization 2 ≤ 1 + p := hlog
    _ ≤ u := by omega
    _ ≤ _ := hub
