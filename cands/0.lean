import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro c hc hpow a S b u ha hcard hsub hprime t ht f h q hsole hlargest hzex hlarge
  have hS3 : ∀ x ∈ S, 3 ≤ x := by
    intro x hx
    have := hsub hx
    simp only [Finset.mem_Icc] at this
    exact this.1
  have ht3 : 3 ≤ t := hS3 t ht
  have hhS : h ∈ S := hlargest.1.1
  have hqS : q ∈ S := by
    induction hlarge with
    | refl => exact hhS
    | tail _ hstep ih => exact hstep.1.1
  have hq3 : 3 ≤ q := hS3 q hqS
  refine ⟨0, 0, ?_⟩
  simp only [Nat.add_zero, pow_zero, Nat.mul_one]
  omega
