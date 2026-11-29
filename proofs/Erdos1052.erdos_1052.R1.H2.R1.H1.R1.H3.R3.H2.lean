import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3
-- Credit: @dogaozden
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →     ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧       ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →     padicValNat 2 n % 4 = 2 →     padicValNat 2 n + 1 =       ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →     5 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∣ n → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →     (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →     padicValNat 2 n ≤ A

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hmod heq h5 h5n h3 hq
  exfalso
  have hodd : padicValNat 2 n = 4 * (padicValNat 2 n / 4) + 2 := by omega
  have h3dvd : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hpow : (2 : ℕ) ^ padicValNat 2 n = 2 ^ (4 * (padicValNat 2 n / 4) + 2) := by rw [hodd]
    rw [hpow, pow_add, pow_mul]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h16, show (2:ℕ)^2 = 4 by norm_num]
    have hmod : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 ≡ 1 * 4 [MOD 3] := by
      have : (16 : ℕ) ≡ 1 [MOD 3] := by decide
      have h1 := Nat.ModEq.pow (padicValNat 2 n / 4) this
      have := h1.mul (Nat.ModEq.refl 4)
      simpa using this
    have : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 + 1 ≡ 4 + 1 [MOD 3] := hmod.add (Nat.ModEq.refl 1)
    have h5m : (4 + 1 : ℕ) ≡ 0 [MOD 3] := by decide
    have hz : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 + 1 ≡ 0 [MOD 3] := this.trans h5m
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hz)
  exact h3 h3dvd
