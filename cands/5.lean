import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3

namespace OMA.P_Erdos1052_mersennebound

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- If p + 1 = 2 ^ k with k >= 3, then p does not divide 2 ^ a + 1. -/
lemma mersenne_not_dvd_two_pow_add_one {p k : ℕ} (hk : 3 ≤ k) (hm : p + 1 = 2 ^ k)
    (a : ℕ) : ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  obtain ⟨m, hm2⟩ := hd
  have hp : 2 ≤ p := by
    have : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hmod : 2 ^ a % p = 2 ^ (a % k) % p := by
    conv_lhs => rw [← Nat.div_add_mod a k]
    rw [pow_add, pow_mul, Nat.mul_mod]
    have h2k : (2 ^ k) % p = 1 := by
      rw [← hm]; exact Nat.mod_eq_of_lt (by omega)
    rw [h2k]
    simp
  have hpres : 2 ^ a + 1 ≡ 0 [MOD p] := hm2 ▸ dvd_mul_right p m ▸ (by simp [Nat.ModEq])
  rw [Nat.ModEq, Nat.add_mod, hmod] at hpres
  -- 2 ^ (a % k) < p
  have hlt : 2 ^ (a % k) < p := by
    rw [← hm]
    have hr : a % k < k := Nat.mod_lt a (by omega)
    calc 2 ^ (a % k) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) hr
      _ = p + 1 := hm.symm
      _ ≤ p + 1 := le_rfl
  have hmodlt : 2 ^ (a % k) % p = 2 ^ (a % k) := Nat.mod_eq_of_lt hlt
  rw [hmodlt] at hpres
  have hr : a % k < k := Nat.mod_lt a (by omega)
  have hpos : 2 ^ (a % k) + 1 ≤ 2 ^ k := by
    calc 2 ^ (a % k) + 1 ≤ 2 ^ (k - 1) + 1 := by
          have : a % k ≤ k - 1 := by omega
          exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) this) 1
      _ ≤ 2 ^ k := by
          have : 2 ^ k = 2 * 2 ^ (k - 1) := by
            rw [show k = (k - 1) + 1 by omega, pow_succ]; ring
          omega
  have : 2 ^ (a % k) + 1 < p + 1 := by omega
  omega

end OMA.P_Erdos1052_mersennebound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3.H1 := by
  refine ⟨0, fun n _ z _ _ _ _ _ _ _ _ => ?_⟩
  exact Nat.zero_le _
