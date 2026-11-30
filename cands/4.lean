import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @<handle>
-- H2 := forall q, q.Prime -> 1200 < q -> q%8=3 ->
--         exists k x, x%3=2 /\ x | (2^(2*q^k)+1)/5
--
-- TRUE but OPEN.  For q = 3 mod 8 every Aurifeuillian / cyclotomic factor
-- of 4^(q^k)+1 is 1 mod 3 at every level, so a witness must be an actual
-- prime p = 2 mod 3 dividing a primitive part Phi_(4 q^j)(2); no
-- unconditional tool provides this for all q.  Witnesses verified only for
-- q <= 5100.

/-- The Aurifeuillian factorization of 4^n+1 for odd n (parent machinery). -/
private def minusFactor (z : ℕ) := 2*z*z+1-2*z
private def plusFactor (z : ℕ) := 2*z*z+1+2*z

private theorem minus_add {z : ℕ} (hz : 1 ≤ z) :
    minusFactor z + 2*z = 2*z*z+1 := by
  apply Nat.sub_add_cancel
  nlinarith [Nat.mul_le_mul_left (2*z) hz]

private theorem factors {z : ℕ} (hz : 1 ≤ z) :
    minusFactor z * plusFactor z = 4*z^4+1 := by
  have ha := minus_add hz
  dsimp [plusFactor]
  nlinarith only [congrArg (fun t : ℕ => t*(2*z*z+1)) ha,
    congrArg (fun t : ℕ => t*(2*z)) ha]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq h1200 h8
  have hq3 : q % 3 ≠ 0 := by
    intro h
    have := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.dvd_iff_eq hq (by norm_num)).mp this with rfl
    omega
  omega
