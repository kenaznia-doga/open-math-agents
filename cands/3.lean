import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 ->
--   exists k x : Nat, x%3=2 /\ x | (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- 4^k is congruent to 1 modulo 3. -/
private theorem four_pow_mod_three (k : Nat) : (4 : Nat) ^ k % 3 = 1 := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    decide

/-- For q odd, 5 divides 2^(2q)+1. -/
private theorem five_dvd {q : Nat} (hq : q % 2 = 1) :
    5 ∣ (2 : Nat) ^ (2 * q) + 1 := by
  obtain ⟨t, ht⟩ : ∃ t, q = 2 * t + 1 := ⟨q / 2, by omega⟩
  subst ht
  have e : (2 : Nat) ^ (2 * (2 * t + 1)) = 4 ^ (2 * t + 1) := by
    rw [pow_mul]
  rw [e]
  have h4 : (4 : Nat) ^ (2 * t + 1) % 5 = 4 := by
    induction t with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      rw [Nat.mul_mod, ih]
      decide
  omega

/-- For q congruent to 3 mod 8, 2^(2q) is congruent to 1 mod 3. -/
private theorem pow_mod_three {q : Nat} (hq : q % 8 = 3) :
    (2 : Nat) ^ (2 * q) % 3 = 1 := by
  have e : (2 : Nat) ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [e]
  exact four_pow_mod_three q

/-- The quotient (2^(2q)+1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : Nat} (hq : q % 8 = 3) :
    ((2 : Nat) ^ (2 * q) + 1) / 5 % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h1 : (2 : Nat) ^ (2 * q) + 1 = 5 * t := ht
  have h2 : (5 * t) % 3 = 2 := by rw [← h1]; omega
  have ht3 : t % 3 = 1 := by omega
  rw [h1, Nat.mul_div_cancel_left t (by decide : 0 < 5)]
  exact ht3

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
