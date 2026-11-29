import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_sq_dvd_of_dvd_sq {F Q c P : ℕ} (hP : Squarefree P) (hcP : c.Coprime P)
    (h : F * Q ∣ c * P) : (Nat.gcd F Q) ^ 2 ∣ c := by
  set g := Nat.gcd F Q with hg
  have hgF : g ∣ F := Nat.gcd_dvd_left F Q
  have hgQ : g ∣ Q := Nat.gcd_dvd_right F Q
  have hg2 : g ^ 2 ∣ F * Q := by
    rw [pow_two]
    exact mul_dvd_mul hgF hgQ
  have hg2' : g ^ 2 ∣ c * P := hg2.trans h
  have hcop : Nat.Coprime (g ^ 2) P := by
    apply Nat.Coprime.pow_left
    exact (Nat.Coprime.coprime_dvd_left hgF hcP)
  exact hcop.dvd_of_dvd_mul_right hg2'

theorem e1052_dvd_c_of_sq_dvd {F c P : ℕ} (hP : Squarefree P) (hcP : c.Coprime P)
    (h : F ∣ c * P) : ∀ d : ℕ, d ^ 2 ∣ F → d ∣ c := by
  intro d hd
  have hdF : d ∣ F := (pow_dvd_of_le_of_pow_dvd (by norm_num : 1 ≤ 2) hd)
  have hd2 : d ^ 2 ∣ c * P := hd.trans h
  have hdcop : Nat.Coprime d P := (Nat.Coprime.coprime_dvd_left hdF hcP)
  have hd2cop : Nat.Coprime (d ^ 2) P := hdcop.pow_left 2
  have hd2c : d ^ 2 ∣ c := hd2cop.dvd_of_dvd_mul_right hd2
  have hsq : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpd2
    have hpd : p ∣ d := hp.dvd_of_dvd_pow hpd2
    have hpdF : p ∣ F := hpd.trans hdF
    have hp2F : p ^ 2 ∣ F := hpd2.trans hd
    exact (hP p hp) hp2F
  exact Nat.squarefree_iff_prime_squarefree.mp hsq d (by rw [pow_two]; exact dvd_refl d) ▸
    (by simpa using hd2c)

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcP h
  exact ⟨OMA.Helpers.e1052_sq_dvd_of_dvd_sq hP hcP h,
    OMA.Helpers.e1052_dvd_c_of_sq_dvd hP hcP h⟩
