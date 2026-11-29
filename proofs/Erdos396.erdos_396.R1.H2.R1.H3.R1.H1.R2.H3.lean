import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro h1 h2 k hk hex
  obtain ⟨n, hn⟩ := hex
  refine ⟨(k + 2).factorial ^ 2 - (k + 2) - 1, ?_, ?_⟩
  · have hfac : 1 ≤ (k + 2).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hle : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by nlinarith
    omega
  · intro j hj hjk p hp hpk
    have hfac : 1 ≤ (k + 2).factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hle : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by nlinarith
    have haj : (k + 2).factorial ^ 2 - (k + 2) - 1 + j
        = (k + 2).factorial ^ 2 - ((k + 2) + 1 - j) := by omega
    have hcpos : 0 < (k + 2) + 1 - j := by omega
    have hcle : (k + 2) + 1 - j ≤ k + 2 := by omega
    have hcop : ¬ p ∣ (k + 2).factorial ^ 2 := by
      intro hd
      obtain ⟨q, hq⟩ := hp.dvd_of_dvd_pow hd
      have := (Nat.Prime.dvd_factorial hp).mp hq
      omega
    by_cases hpdvd : p ∣ (k + 2).factorial ^ 2 - ((k + 2) + 1 - j)
    · -- p | a+j. Then p | (k+2)!^2 - c, so p | c (since p | difference with c).
      -- But c ∈ [1, k+2] < p, contradiction.
      have hpc : p ∣ ((k + 2) + 1 - j) := by
        have h1 : p ∣ (k + 2).factorial ^ 2 := by
          have := Nat.dvd_add hpdvd (dvd_refl ((k + 2) + 1 - j))
          rwa [Nat.sub_add_cancel (by omega : (k + 2) + 1 - j ≤ (k + 2).factorial ^ 2)] at this
        exact absurd h1 hcop
      have := Nat.le_of_dvd hcpos hpc
      omega
    · rw [haj, Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _
