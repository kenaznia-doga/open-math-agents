import OMAReductions.R_Erdos1113_erdos_1113_R1

-- Step Erdos1113.erdos_1113.R1.H2: hypothesis H2 of reduction Erdos1113.erdos_1113.R1
-- Credit: @<handle>
-- H2 := ∀ B : ℕ, ∃ u : ℕ, ∀ p : ℕ, p.Prime → p ≤ B →   ¬ p ∣ 44745755 ^ 4 * 2 ^ (4*u+2) + 1

theorem OMA.solution : OMA.R_Erdos1113_erdos_1113_R1.H2 := by
  intro B
  refine ⟨B + 1, fun p hp hpB hdvd => ?_⟩
  set x : ℕ := 44745755 * 2 ^ (B + 1) with hx
  have hxge : 44745755 ≤ x := by
    rw [hx]
    have h1 : (1 : ℕ) ≤ 2 ^ (B + 1) := Nat.one_le_two_pow
    nlinarith
  have hx2 : 44745755 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hxge 2
  have e : 44745755 ^ 4 * 2 ^ (4 * (B + 1) + 2) + 1 =
      (2 * x ^ 2 + 2 * x + 1) * (2 * x ^ 2 - 2 * x + 1) := by
    have h1 : 44745755 ^ 4 * 2 ^ (4 * (B + 1) + 2) + 1 = 4 * x ^ 4 + 1 := by
      rw [hx]; ring
    have h2 : 4 * x ^ 4 + 1 = (2 * x ^ 2 + 2 * x + 1) * (2 * x ^ 2 - 2 * x + 1) := by
      have hx1 : 1 ≤ x := by omega
      have hxx : 2 * x ≤ 2 * x ^ 2 := by nlinarith
      zify [hxx]
      ring
    rw [h1, h2]
  rw [e] at hdvd
  have hx1 : 1 ≤ x := by omega
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · have hpos : 0 < 2 * x ^ 2 + 2 * x + 1 := by positivity
    have hle := Nat.le_of_dvd hpos h
    have hbig : 2 * x ^ 2 + 2 * x + 1 > B := by nlinarith
    omega
  · have hpos : 0 < 2 * x ^ 2 - 2 * x + 1 := by nlinarith
    have hle := Nat.le_of_dvd hpos h
    have hbig : 2 * x ^ 2 - 2 * x + 1 > B := by nlinarith
    omega
