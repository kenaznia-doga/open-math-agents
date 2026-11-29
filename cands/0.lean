import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H1
-- Credit: @dogaozden (Claude Opus agent)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4.H1 := by
  intro m L
  induction L with
  | zero => simp
  | succ L ih =>
    have e : m + (L + 1) = (m + L) + 1 := by ring
    rw [e, Nat.succ_descFactorial_succ, Finset.prod_range_succ, pow_succ]
    have key := Nat.succ_mul_centralBinom_succ (m + L)
    calc (m + L + 1) * (m + L).descFactorial L * (m + L + 1).centralBinom
        = (m + L).descFactorial L * ((m + L + 1) * (m + L + 1).centralBinom) := by ring
      _ = (m + L).descFactorial L * (2 * (2 * (m + L) + 1) * (m + L).centralBinom) := by
          rw [key]
      _ = 2 * (2 * (m + L) + 1) * ((m + L).descFactorial L * (m + L).centralBinom) := by ring
      _ = _ := by rw [ih]; ring
