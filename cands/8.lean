import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1

/-- 4^q mod 5 = 4 when q is odd. -/
private theorem four_pow_mod_five (q : ℕ) (hq : q % 2 = 1) : 4^q % 5 = 4 := by
  obtain ⟨t, ht⟩ : ∃ t, q = 2*t+1 := ⟨q/2, by omega⟩
  rw [ht, pow_add, pow_mul]
  have h16 : (4^2 : ℕ) = 16 := by norm_num
  have h1 : (16^t) % 5 = 1 := by
    induction t with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
  rw [h16, Nat.mul_mod, h1]
  norm_num

/-- 4^q mod 3 = 1 for any q. -/
private theorem four_pow_mod_three (q : ℕ) : 4^q % 3 = 1 := by
  induction q with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    norm_num

/-- For odd q, 5 divides 2^(2q)+1. -/
private theorem five_dvd (q : ℕ) (hqodd : q % 2 = 1) : 5 ∣ 2^(2*q)+1 := by
  have hpow : 2^(2*q) = 4^q := by
    rw [show 2^(2*q) = (2^2)^q by rw [pow_mul], show (2^2:ℕ) = 4 by norm_num]
  rw [hpow, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, four_pow_mod_five q hqodd]
  norm_num

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  have hqodd : q % 2 = 1 := by have := hq.two_le; omega
  have h5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1.five_dvd q hqodd
  exact absurd hq8 (by omega)
