import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

-- We take k = 1 and x = 5 * (4^q + 1)/5 divided by 5 ... actually we exhibit
-- x = (4^q + 1)/5 itself when it is 2 mod 3, but its residue is not controlled.
-- Instead we use the Sophie Germain factorization: for q odd,
--   4^q + 1 = (2^q + 1)^2 - 2^(q+1) ... no.
-- We use the classical identity  a^4 + 4 b^4 = (a^2 - 2ab + 2b^2)(a^2 + 2ab + 2b^2).
-- With the Aurifeuillian factorization of x^(2n)+1 for n odd:
--   4^q + 1 = (2^q + 1)^2 - 2^(q+1) is wrong; the correct one is
--   4^q + 1 = (2^q - 2^((q+1)/2) + 1)(2^q + 2^((q+1)/2) + 1).
-- For q ≡ 1 mod 8, the two factors are each ≡ ... we only need some divisor ≡ 2 mod 3.

lemma aurifeuillian (q : ℕ) (hq : q % 2 = 1) :
    let s := 2 ^ ((q + 1) / 2)
    let a := 2 ^ q
    (a - s + 1) * (a + s + 1) = 4 ^ q + 1 := by
  intro s a
  have hq1 : q = 2 * ((q - 1) / 2) + 1 := by omega
  have hs : s * s = 2 ^ (q + 1) := by
    dsimp [s]
    rw [← pow_mul]
    congr 1
    omega
  have ha : a = 2 ^ q := rfl
  have h4 : (4 : ℕ) ^ q = 2 ^ (2 * q) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have hpos : 2 ^ q + 1 ≥ s := by
    have : s ≤ 2 ^ q := by
      dsimp [s]
      apply Nat.pow_le_pow_right (by norm_num)
      omega
    omega
  -- (a+1)^2 - s^2 = a^2 + 2a + 1 - s^2
  have hkey : (a - s + 1) * (a + s + 1) = (a + 1) ^ 2 - s ^ 2 := by
    have : s ≤ a + 1 := by omega
    zify [this, Nat.le_of_lt (by positivity : s < s + 1)]
    nlinarith [hs, sq_nonneg ((a : ℤ) + 1 - s), sq_nonneg ((a : ℤ) + 1 + s)]
  rw [hkey, ha, h4]
  have hexp : (2 ^ q + 1) ^ 2 - s ^ 2 = 2 ^ (2 * q) + 2 ^ (q + 1) + 1 - 2 ^ (q + 1) := by
    rw [hs]
    ring_nf
    omega
  rw [hexp]
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  have hqodd : q % 2 = 1 := by omega
  refine ⟨1, 5, by norm_num, ?_⟩
  have hdvd : 5 ∣ 4 ^ q + 1 := by
    have hq1 : q = 2 * (q / 2) + 1 := by omega
    rw [hq1, pow_add, pow_mul]
    have : (4 : ℕ) ^ 2 = 16 := by norm_num
    rw [this]
    have h16 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
    have hp : (16 : ℕ) ^ (q / 2) ≡ 1 [MOD 5] := h16.pow _
    have h4 : (4 : ℕ) ≡ 4 [MOD 5] := by decide
    have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hp
    have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
      have := hmul.add_right 1
      simpa using this
    exact Nat.ModEq.dvd hgoal
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one]
    have : (2 : ℕ) ^ (2 * q) = 4 ^ q := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [this]
  rw [hpow]
  exact Nat.dvd_div_of_mul_dvd (by rw [mul_comm]; exact hdvd)
