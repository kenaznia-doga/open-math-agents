import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

namespace OMA.E396Odd

open Finset

end OMA.E396Odd

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H2 := by
  intro k hk5 hodd
  obtain ⟨m, hm⟩ := hodd
  refine ⟨(Nat.factorial (k + 1)) ^ 2 - 1, ?_, ?_, ?_⟩
  · have hf : 2 ≤ Nat.factorial (k + 1) := by
      have := Nat.factorial_le (show 2 ≤ k + 1 by omega)
      simpa using this
    have h2 : 2 ^ 2 ≤ (Nat.factorial (k + 1)) ^ 2 := Nat.pow_le_pow_left hf 2
    omega
  · exact Nat.dvd_sub (Nat.dvd_refl _) (by norm_num : (1:ℕ) ∣ 1) |>.trans
      (by rw [Nat.sub_self]; exact dvd_rfl)
  · intro p hp hpk i hi hdiv
    have hfac : 2 ≤ Nat.factorial (k + 1) := by
      have := Nat.factorial_le (show 2 ≤ k + 1 by omega)
      simpa using this
    have h2 : 2 ^ 2 ≤ (Nat.factorial (k + 1)) ^ 2 := Nat.pow_le_pow_left hfac 2
    have hnpos : 0 < (Nat.factorial (k + 1)) ^ 2 - 1 := by omega
    have hn : (Nat.factorial (k + 1)) ^ 2 - 1 - i = 0 := by
      have : i ≤ k := hi
      have hle : i + 1 ≤ (Nat.factorial (k + 1)) ^ 2 - 1 := by
        have h1 : k + 1 ≤ Nat.factorial (k + 1) := Nat.self_le_factorial _
        nlinarith
      omega
    rw [hn]
    exact Nat.zero_le _
