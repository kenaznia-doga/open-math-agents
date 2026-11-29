import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_sq_dvd_of_sqfree_coprime {a c P : ℕ} (hP : Squarefree P) (hcop : c.Coprime P)
    (h : a ^ 2 ∣ c * P) : a ^ 2 ∣ c := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp
  have hapos : 0 < a ^ 2 := by positivity
  -- factor a by primes: it suffices to show for each prime power p^k || a, p^(2k) | c.
  -- Use multiplicity: Nat.factorization.
  rw [← Nat.factorization_le_iff_dvd (by positivity : (0:ℕ) < a^2) (by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp at h
      rcases Nat.eq_zero_or_pos P with hP0 | hP0
      · subst hP0; simp at h
      · omega
    · omega)]
  intro p
  rw [Nat.factorization_pow]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · -- compare with c*P
    have hcP : a^2 ∣ c * P := h
    have hle := (Nat.factorization_le_iff_dvd (by positivity : (0:ℕ) < a^2)
      (by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc; simp at h; omega
        · omega) |>.mpr hcP) p
    rw [Nat.factorization_pow] at hle
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    rw [Nat.factorization_mul (by
        rcases Nat.eq_zero_or_pos c with hc | hc
        · subst hc; norm_num
        · omega) (by
        rcases Nat.eq_zero_or_pos P with hP0 | hP0
        · subst hP0
          -- a^2 | c*0 = 0 possible; if P=0 then ... but coprime c 0 means c=1
          rw [Nat.coprime_zero_right] at hcop
          subst hcop
          simp
        · omega)] at hle
    simp only [Finsupp.coe_add, Pi.add_apply] at hle
    rw [Nat.factorization_eq_zero_of_not_dvd, zero_add] at hle
    · exact hle
    · -- p does not divide P: P squarefree and p | c (need careful)
      -- Since c coprime P and if p | P and p | c impossible; but p might not divide c either.
      -- If p | P then P squarefree gives factorization P p ≤ 1.
      -- Actually we need factorization P p = 0. Not always (p may divide P, once).
      -- Hmm.  But then p^2 ∤ P and gcd considerations give that 2*mult(a,p) ≤ mult(c,p).
      -- So handle: if p | P, then p ∤ c, so mult(c,p) = 0, mult(P,p) = 1, so mult(a^2,p) ≤ 1
      -- which forces mult(a,p) = 0. Good.
      by_cases hpP : p ∣ P
      · have hpc : ¬ p ∣ c := by
          intro hpc
          have := hcop
          rw [Nat.coprime_comm] at this
          exact (Nat.Prime.coprime_iff_not_dvd hp).mp ((Nat.coprime_comm).mp this) hpc
        rw [Nat.factorization_eq_zero_of_not_dvd hpc] at hle
        rw [Nat.factorization_eq_zero_of_not_dvd hpc]
        -- hle : mult(a^2,p) ≤ 0 + mult(P,p); mult(P,p) ≤ 1.
        -- mult(a^2,p) = 2*mult(a,p), and we want 2*mult(a,p) ≤ 0, i.e. mult(a,p)=0.
        have hPle : P.factorization p ≤ 1 := by
          have := hP p
          rw [Squarefree] at this
          exact this
        have : a^2.factorization p = 0 := by
          have ha2 : a^2.factorization p = 2 * a.factorization p := by
            rw [Nat.factorization_pow]; simp
          omega
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpP]
  · -- p not prime: both sides zero
    rw [Nat.factorization_eq_zero_of_not_dvd]
    · rw [Nat.factorization_eq_zero_of_not_dvd]
      · omega
      · intro hd
        have hpp : p.Prime := by
          rcases Nat.eq_zero_or_one p with h | h
          · subst h; simp at hd; omega
          · exact (Nat.prime_iff).mpr ⟨h, fun m hm => by
              have := Nat.le_of_dvd (by omega) hm
              omega⟩
        exact hp hpp
    · intro hd
      have hpp : p.Prime := by
        rcases Nat.eq_zero_or_one p with h | h
        · subst h; simp at hd; omega
        · exact (Nat.prime_iff).mpr ⟨h, fun m hm => by
            have := Nat.le_of_dvd (by omega) hm
            omega⟩
      exact hp hpp

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcop hdvd
  constructor
  · -- gcd F Q squared divides c
    have hsq : (Nat.gcd F Q) ^ 2 ∣ F * Q := by
      have h1 : Nat.gcd F Q ∣ F := Nat.gcd_dvd_left F Q
      have h2 : Nat.gcd F Q ∣ Q := Nat.gcd_dvd_right F Q
      exact mul_dvd_mul h1 h2
    exact OMA.Helpers.e1052_sq_dvd_of_sqfree_coprime hP hcop (hsq.trans hdvd)
  · intro d hd
    exact OMA.Helpers.e1052_sq_dvd_of_sqfree_coprime hP hcop (hd.trans hdvd)
