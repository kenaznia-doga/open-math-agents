import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H2
-- Credit: @dogaozden (Claude Opus agent)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H2 := by
  intro m j p r hp hj hjp hdvd s hs1 hsr
  have hps : p ^ s ∣ m + j := (pow_dvd_pow p hsr).trans hdvd
  have hpq : p ≤ p ^ s := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos hs1
  obtain ⟨c, hc⟩ := hps
  have hdm := Nat.div_add_mod m (p ^ s)
  have hr := Nat.mod_lt m (pow_pos hp.pos s)
  have h1 : p ^ s * (m / p ^ s) < p ^ s * c := by omega
  have h2 : p ^ s * c < p ^ s * (m / p ^ s + 2) := by rw [mul_add]; omega
  have c1 := Nat.lt_of_mul_lt_mul_left h1
  have c2 := Nat.lt_of_mul_lt_mul_left h2
  have hc' : c = m / p ^ s + 1 := by omega
  rw [hc', mul_add, mul_one] at hc
  omega
