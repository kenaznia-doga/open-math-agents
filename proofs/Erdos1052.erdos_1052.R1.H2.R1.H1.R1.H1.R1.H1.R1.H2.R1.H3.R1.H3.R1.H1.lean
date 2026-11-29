import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1
-- Credit: @dogaozden
-- H1 := ∀ n t u : ℕ, Erdos1052.IsUnitaryPerfect n →
     (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) → n.factorization 3=7 →
     33≤t → Odd u → padicValNat 2 n=2^t*u → u=1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n t u hn huniq he ht hu ha
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((huniq r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨P, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [ha] at E
  by_contra hu1
  have hu3 : 3 ≤ u := by
    rcases hu with ⟨k, hk⟩
    omega
  have hbig : 2 ^ 33 * 3 ≤ 2 ^ t * u := by
    have h1 : 2 ^ 33 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    calc 2 ^ 33 * 3 ≤ 2 ^ t * 3 := Nat.mul_le_mul_right 3 h1
      _ ≤ 2 ^ t * u := Nat.mul_le_mul_left _ hu3
  have haodd : Odd (2 ^ t * u) := by
    have hev : Even (2 ^ t) := by
      cases t with
      | zero => omega
      | succ k => exact ⟨2 ^ k, by ring⟩
    rcases hev with ⟨c, hc⟩
    rcases hu with ⟨d, hd⟩
    exact ⟨c * (2 * d + 1) - c * d * 2 + c * 2 * d, by rw [hc, hd]; ring⟩
  have h3dvd : 3 ∣ 2 ^ (2 ^ t * u) + 1 := by
    rcases haodd with ⟨k, hk⟩
    rw [hk, pow_succ]
    omega
  have h38 : 3 ^ 8 ∣ (2 ^ (2 ^ t * u) + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
    have h1 : 3 ∣ 2 ^ (2 ^ t * u) + 1 := h3dvd
    have h2 : 3 ^ 7 ∣ 1 + 3 ^ 7 := by
      rw [show (1 : ℕ) + 3 ^ 7 = 3 ^ 7 + 1 from by ring]
      exact Nat.dvd_add_self_left.mpr (dvd_refl _) |>.trans (by norm_num)
    have := mul_dvd_mul h1 h2
    rw [show (3 : ℕ) ^ 8 = 3 * 3 ^ 7 from by norm_num] at this ⊢
    exact this.mul_right _
  have hbudget := budget_kernel3 (P := P) (m := 2 ^ t * u)
    (fun p hp => (kernel_balance_one hn h3pf (by decide) hsimple).1 p hp)
    (kernel_balance_one hn h3pf (by decide) hsimple).2.1 E
  exact hbudget h38
