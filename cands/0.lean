import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R4.H2.R2.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1.H1 := by
  intro p n i hp hin hip h2 hdiv
  by_cases hd : p ∣ n - i
  · have hpi := hdiv hd
    have hmod : n % p = i := by
      obtain ⟨c, hc⟩ := hd
      have e : n = i + p * c := by omega
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]
    have hne : n - i ≠ 0 := by omega
    have hv : (n - i).factorization p ≤ 1 := by
      by_contra hc
      push_neg at hc
      have hsq : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hne).mpr hc
      have := Nat.le_of_dvd (by omega) hsq
      omega
    have hmem : 1 ∈ (Finset.Icc 1 (Nat.log p (2 * n))).filter
        (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
      rw [Finset.mem_filter, Finset.mem_Icc, pow_one]
      exact ⟨⟨le_rfl, Nat.le_log_of_pow_le hp.one_lt (by rw [pow_one]; omega)⟩, by omega⟩
    have := Finset.card_pos.mpr ⟨1, hmem⟩
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
