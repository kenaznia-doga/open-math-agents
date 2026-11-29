import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_h1_gcd_sq_dvd {F Q c P : ℕ} (hP : Squarefree P) (hcop : c.Coprime P)
    (h : F * Q ∣ c * P) : (Nat.gcd F Q) ^ 2 ∣ c := by
  have hP' : Squarefree P := hP
  -- gcd(F,Q)^2 divides F*Q
  have hdvd : (Nat.gcd F Q) ^ 2 ∣ F * Q := by
    rw [pow_two]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_left F Q) (Nat.gcd_dvd_right F Q)
  have h2 : (Nat.gcd F Q) ^ 2 ∣ c * P := hdvd.trans h
  -- Since P is squarefree and coprime to c, gcd(F,Q)^2 coprime to P
  set g := Nat.gcd F Q with hg
  have hgP : g.Coprime P := by
    -- g divides F*Q divides c*P, and gcd(g,P) divides P and c*P
    -- Actually: g^2 | c*P, and P squarefree, so gcd(g,P) = 1 since gcd(g,P)^2 | c*P and also | P^2... 
    -- Simpler: any prime p | g and p | P gives p^2 | c*P, but p^2 | P impossible (squarefree)
    by_contra hne
    obtain ⟨p, hp, hpg, hpP⟩ := Nat.exists_prime_and_dvd hne
    have hpP' : p ∣ P := hpP
    have hpg' : p ∣ g := hpg
    have hp2g : p * p ∣ g * g := mul_dvd_mul hpg' hpg'
    have hp2 : p ^ 2 ∣ g ^ 2 := by rw [pow_two]; exact hp2g
    have hp2cP : p ^ 2 ∣ c * P := hp2.trans h2
    have hpP2 : p ^ 2 ∣ P := by
      -- p^2 | c*P and p | P, so p | c*P... need p^2 | P since P squarefree and p|c or p|P
      -- We have p | P. Write P = p * P'. Then c*P = c*p*P'. p^2 | c*p*P' means p | c*P'.
      -- P squarefree means p ∤ P', so p | c. But c coprime P, and p | P, contradiction.
      obtain ⟨P', rfl⟩ := hpP'
      have hP' : Squarefree (p * P') := hP
      have hnotdvd : ¬ p ∣ P' := by
        intro hd
        have : p * p ∣ p * P' := mul_dvd_mul_left p hd
        exact hP'.not_dvd_of_square_dvd_pow (by rw [pow_two]; exact this) hp
      -- p^2 | c * (p * P')
      have : p ^ 2 ∣ c * (p * P') := hp2cP
      rw [show c * (p * P') = p * (c * P') by ring] at this
      have hp_cP' : p ∣ c * P' := (Nat.dvd_mul_right p (c * P')).mp (by
        rw [pow_two] at this; exact this)
      rcases (hp.dvd_mul).mp hp_cP' with hc | hP''
      · -- p | c contradicts coprime
        exact hcop.not_dvd_of_dvd_of_dvd hc hpP'
      · exact hnotdvd hP''
    have : p * p ∣ p * P' := by
      rw [pow_two] at hpP2; exact hpP2
    have hd : p ∣ P' := (Nat.mul_dvd_mul_iff_left hp.pos).mp (by rw [pow_two]; exact this)
    have : p * p ∣ p * P' := by rw [pow_two]; exact mul_dvd_mul_left p hd
    exact hP'.not_dvd_of_square_dvd_pow (by rw [pow_two]; exact this) hp
  -- Now g^2 | c*P and g coprime P, so g^2 | c
  exact (hgP.pow_left 2).dvd_of_dvd_mul_right h2

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcop h
  refine ⟨?_, ?_⟩
  · exact OMA.Helpers.e1052_h1_gcd_sq_dvd hP hcop h
  · intro d hd
    -- d^2 | F, F*Q | c*P, so d^2 | c*P
    have h1 : d ^ 2 ∣ F * Q := hd.trans (dvd_mul_right F Q)
    have h2 : d ^ 2 ∣ c * P := h1.trans h
    -- d coprime to P since d | F, d^2 | c*P; any p | d and p | P gives p^2 | c*P contradicting squarefree
    have hdP : d.Coprime P := by
      by_contra hne
      obtain ⟨p, hp, hpd, hpP⟩ := Nat.exists_prime_and_dvd hne
      have hp2d : p * p ∣ d * d := mul_dvd_mul hpd hpd
      have hp2 : p ^ 2 ∣ d ^ 2 := by rw [pow_two]; exact hp2d
      have hp2cP : p ^ 2 ∣ c * P := hp2.trans h2
      obtain ⟨P', rfl⟩ := hpP
      have hPsf : Squarefree (p * P') := hP
      have hnotdvd : ¬ p ∣ P' := by
        intro hd'
        have hpp : p * p ∣ p * P' := mul_dvd_mul_left p hd'
        exact hPsf.not_dvd_of_square_dvd_pow (by rw [pow_two]; exact hpp) hp
      have hpcP' : p ^ 2 ∣ p * (c * P') := by
        rw [show c * (p * P') = p * (c * P') by ring] at hp2cP; exact hp2cP
      have hp_cP' : p ∣ c * P' := (Nat.dvd_mul_right p (c * P')).mp (by
        rw [pow_two] at hpcP'; exact hpcP')
      rcases (hp.dvd_mul).mp hp_cP' with hc | hP''
      · exact hcop.not_dvd_of_dvd_of_dvd hc hpP
      · exact hnotdvd hP''
    exact (hdP.pow_left 2).dvd_of_dvd_mul_right h2
