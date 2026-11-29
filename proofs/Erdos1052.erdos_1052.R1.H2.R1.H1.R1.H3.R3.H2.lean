import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hmod heq h5 h5n h3 hq
  exfalso
  have hodd : padicValNat 2 n = 4 * (padicValNat 2 n / 4) + 2 := by omega
  have h3dvd : 3 ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [hodd, pow_add, pow_mul]
    have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
    rw [h16, show (2:ℕ)^2 = 4 by norm_num]
    have hmod : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 ≡ 1 * 4 [MOD 3] := by
      have h1 : (16 : ℕ) ≡ 1 [MOD 3] := by decide
      have h2 := Nat.ModEq.pow (padicValNat 2 n / 4) h1
      have h3' := h2.mul (Nat.ModEq.refl 4)
      simpa using h3'
    have h4 : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 + 1 ≡ 4 + 1 [MOD 3] :=
      hmod.add (Nat.ModEq.refl 1)
    have h5' : (4 + 1 : ℕ) ≡ 0 [MOD 3] := by decide
    have hz : (16 : ℕ) ^ (padicValNat 2 n / 4) * 4 + 1 ≡ 0 [MOD 3] := h4.trans h5'
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hz)
  exact h3 h3dvd
