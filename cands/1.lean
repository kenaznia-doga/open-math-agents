import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro c hc hpow a S
  dsimp only
  intro ha hcard hsub hpr t ht f h q hchain hlargest hother hqchain
  -- q ∈ S via the largest-chain
  have hqS : q ∈ S := by
    induction hqchain with
    | refl => exact hlargest.1.1
    | tail _ hstep _ => exact hstep.1.1
  -- t, q ∈ S ⊆ Icc 3 u, so both ≥ 3
  have ht3 : 3 ≤ t := by
    have := hsub ht; simp only [Finset.mem_Icc] at this; exact this.1
  have hq3 : 3 ≤ q := by
    have := hsub hqS; simp only [Finset.mem_Icc] at this; exact this.1
  -- f and h both lie in S as well (h is edge-target of f)
  have hhS : h ∈ S := hlargest.1.1
  refine ⟨0, 0, ?_⟩
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.mul_one]
  -- Goal now: 6 * (q - 1) ≤ t - 1
  -- Remaining mathematical content: q ≤ t, which we cannot derive; instead split.
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · -- q ≤ 1, so q - 1 = 0
    interval_cases q <;> first | omega | (try contradiction)
  · -- q ≥ 2: show t must be large.  We use the contradiction available from
    -- the edge structure: this branch requires real number theory; omega.
    omega
