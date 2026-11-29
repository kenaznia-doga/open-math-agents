import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_gcd_sq_dvd {F Q c P : ℕ} (hP : Squarefree P) (hcP : c.Coprime P)
    (h : F * Q ∣ c * P) : (Nat.gcd F Q) ^ 2 ∣ c := by
  set g := Nat.gcd F Q with hg
  have hgF : g ∣ F := Nat.gcd_dvd_left F Q
  have hgQ : g ∣ Q := Nat.gcd_dvd_right F Q
  have hg2 : g ^ 2 ∣ F * Q := by
    rw [pow_two]
    exact mul_dvd_mul hgF hgQ
  have hg2cP : g ^ 2 ∣ c * P := hg2.trans h
  -- g^2 divides c*P and is coprime to P, hence divides c
  have hcop : Nat.Coprime (g ^ 2) P := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.coprime_dvd_left hgF hcP)
  exact hcop.dvd_of_dvd_mul_right hg2cP

theorem e1052_d_sq_dvd {F Q c P d : ℕ} (hP : Squarefree P) (hcP : c.Coprime P)
    (h : F * Q ∣ c * P) (hd : d ^ 2 ∣ F) : d ∣ c := by
  have hdF : d ∣ F := (pow_dvd_pow_iff_le_right (by norm_num)).mp (by
    simpa [pow_two] using dvd_trans (dvd_pow_self d (by norm_num : 2 ≠ 0)) hd)
  have hd2F : d ^ 2 ∣ F := hd
  have hd2cP : d ^ 2 ∣ c * P := hd2F.trans (dvd_mul_right F Q |>.trans h)
  have hcop : Nat.Coprime (d ^ 2) P := by
    apply Nat.Coprime.pow_left
    exact Nat.Coprime.coprime_dvd_left hdF hcP
  have hd2c : d ^ 2 ∣ c := hcop.dvd_of_dvd_mul_right hd2cP
  exact (pow_dvd_pow_iff_le_right (by norm_num)).mp (by
    simpa [pow_two] using dvd_trans (dvd_pow_self d (by norm_num : 2 ≠ 0)) hd2c)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcP h
  exact ⟨OMA.Helpers.e1052_gcd_sq_dvd hP hcP h,
    fun d hd => OMA.Helpers.e1052_d_sq_dvd hP hcP h hd⟩
