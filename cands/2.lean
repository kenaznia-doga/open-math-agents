import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

private theorem four_pow_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h2q : 2 ^ (2 * q) % 3 = 1 := by
    have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
    rw [h4]
    have h : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hp := h.pow q
    rw [Nat.ModEq] at hp
    simpa using hp
  omega

private theorem five_dvd {q : ℕ} (hq : q % 8 = 3) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hq4 : q % 4 = 3 := by omega
  have h : (4 : ℕ) ≡ 4 [MOD 5] := by decide
  have hp := h.pow q
  rw [Nat.ModEq] at hp
  have hq' : 4 ^ q % 5 = 4 := by
    rw [hp]; omega
  omega

private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd hq
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have hdiv : (2 ^ (2 * q) + 1) / 5 = t := by rw [← ht]; omega
  rw [hdiv]
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
