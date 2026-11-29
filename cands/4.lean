import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_sq_dvd_of_dvd_mul_squarefree {F Q c P : ℕ} (hP : Squarefree P)
    (hc : c.Coprime P) (h : F * Q ∣ c * P) : (Nat.gcd F Q) ^ 2 ∣ c := by
  set g := Nat.gcd F Q with hg
  have hgF : g ∣ F := Nat.gcd_dvd_left F Q
  have hgQ : g ∣ Q := Nat.gcd_dvd_right F Q
  have hg2 : g ^ 2 ∣ F * Q := by
    rw [pow_two]
    exact mul_dvd_mul hgF hgQ
  have hg2' : g ^ 2 ∣ c * P := hg2.trans h
  have hgP : Nat.Coprime g P := by
    have h1 : Nat.Coprime F P := by
      rw [Nat.coprime_comm]
      exact hc.coprime_dvd_right (dvd_mul_left P c ▸ dvd_mul_right c P ▸ dvd_refl (c * P) ▸
        dvd_trans (dvd_mul_right c P) (dvd_refl (c * P)))
    exact Nat.Coprime.coprime_dvd_left hgF h1
  have hcop : Nat.Coprime (g ^ 2) P := hgP.pow_left 2
  exact hcop.dvd_of_dvd_mul_right hg2'

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hc h
  refine ⟨OMA.Helpers.e1052_sq_dvd_of_dvd_mul_squarefree hP hc h, ?_⟩
  intro d hd
  have hd2 : d ^ 2 ∣ c * P := hd.trans h
  have hdP : Nat.Coprime (d ^ 2) P := by
    have h1 : Nat.Coprime F P := by
      rw [Nat.coprime_comm]
      exact hc.coprime_dvd_right (dvd_mul_left P c ▸ dvd_mul_right c P ▸ dvd_refl (c * P) ▸
        dvd_trans (dvd_mul_right c P) (dvd_refl (c * P)))
    exact Nat.Coprime.coprime_dvd_left hd h1
  have hdc : d ^ 2 ∣ c := hdP.dvd_of_dvd_mul_right hd2
  exact Nat.dvd_of_pow_dvd (by norm_num) hdc
