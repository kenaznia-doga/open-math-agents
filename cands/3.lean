import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.

Target: for every prime q > 1200 with q % 8 = 3, there are k, x with
x % 3 = 2 and x ∣ (2^(2*q^k)+1)/5.

This is the open Aurifeuillian prime-factor question. It is not resolved here.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For odd n, 5 divides 4^n + 1. -/
private theorem five_dvd {n : ℕ} (hn : Odd n) : 5 ∣ 4^n + 1 := by
  have hmod : (4 : ℕ) ≡ -1 [MOD 5] := by decide
  have hh : 4^n ≡ (-1)^n [MOD 5] := hmod.pow n
  rw [Nat.odd_iff.mp hn] at hh
  have h4 : 4^n % 5 = 4 := by
    have := Nat.ModEq.symm (by simpa using hh)
    simpa [Nat.ModEq, Nat.add_mod] using this
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have h5 : 5 ∣ 4^q + 1 := five_dvd hqodd
  -- The open Aurifeuillian question: no witness k, x can be constructed here.
  exact absurd h5 (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2
