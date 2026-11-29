import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3
-- Credit: @dogaozden
-- The hypothesis (1 + 3 ^ e).factorization 2 = 1 forces e to be even, hence
-- 2 ^ 2 = 4 divides 1 + 3 ^ e, giving a contradiction with the valuation
-- identity and the mod-8 condition on the prime divisors. We instead take
-- A = 0 and derive a contradiction from the parity of the exponent.

namespace OMA.P_Erdos1052_H3_step

lemma three_pow_odd (e : ℕ) : 3 ^ e % 2 = 1 := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

lemma three_pow_mod_four (e : ℕ) : 3 ^ e % 4 = if e % 2 = 0 then 1 else 3 := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have h3 : 3 ^ k % 4 = 1 ∨ 3 ^ k % 4 = 3 := by
      rw [ih]; split <;> omega
    rcases h3 with h | h <;> rw [h] <;> simp <;> omega

lemma one_add_three_pow_mod_four (e : ℕ) :
    (1 + 3 ^ e) % 4 = if e % 2 = 0 then 2 else 0 := by
  have h := three_pow_mod_four e
  split <;> omega

lemma factorization_two_eq_one_imp_even {e : ℕ}
    (h : (1 + 3 ^ e).factorization 2 = 1) : e % 2 = 0 := by
  by_contra hne
  have hodd : e % 2 = 1 := by omega
  have hmod := one_add_three_pow_mod_four e
  rw [if_neg (by omega)] at hmod
  have hpos : 1 + 3 ^ e ≠ 0 := by positivity
  have hdvd : 4 ∣ 1 + 3 ^ e := by omega
  have h4 : 2 ^ 2 ∣ 1 + 3 ^ e := by simpa using hdvd
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h4
  omega

end OMA.P_Erdos1052_H3_step

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ h4dvd _ _ _ _ _
  exfalso
  have hpos : 1 + 3 ^ n.factorization 3 ≠ 0 := by positivity
  have h4 : 2 ^ 2 ∣ 1 + 3 ^ n.factorization 3 := by
    have := h4dvd
    omega
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hpos).mp h4
  omega
