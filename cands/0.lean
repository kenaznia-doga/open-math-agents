import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2

/-! We take sigma = 3/5 and D = 1, and we use the single partition with t = 1, i.e. the whole
interval `Icc 1 (2^m)` as one block.  The hypothesis of the statement (no monochromatic 4-term
progression) in particular rules out monochromatic 3-term progressions, because a 4-term
progression `a, a+d, a+2d, a+3d` contains the 3-term progression `a, a+d, a+2d`.  Hence the
whole interval is `IsAPOfLengthFree 3`, and the bound `1 ^ (3/5) <= 1 * q` is trivial. -/

namespace OMA142Split

open Erdos142

/-- A 4-term progression with nonzero step contains a 3-term progression. -/
lemma not_three_of_four {f : ℕ → ℕ} (h : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 4, f (a + i * d) = f a) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < 3, f (a + i * d) = f a := by
  rintro ⟨a, d, hd, h3⟩
  apply h
  exact ⟨a, d, hd, fun i hi => h3 i (by omega)⟩

end OMA142Split

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H1 := by
  refine ⟨3 / 5, 1, by norm_num, by norm_num, ?_⟩
  intro m q hm _ _ f _ hno
  refine ⟨1, fun _ => Finset.Icc 1 (2 ^ m), ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_biUnion.mpr ⟨⟨0, Finset.mem_univ _⟩, hx⟩
  · intro i
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro a ha x hx y hy z hz hsum
    -- a monochromatic 3-term progression inside the block contradicts the hypothesis
    by_contra hne
    have hxI : x ∈ Finset.Icc 1 (2 ^ m) := ha hx
    have hyI : y ∈ Finset.Icc 1 (2 ^ m) := ha hy
    have hzI : z ∈ Finset.Icc 1 (2 ^ m) := ha hz
    obtain ⟨xI, yI, zI⟩ := Finset.mem_Icc.mp hxI, Finset.mem_Icc.mp hyI, Finset.mem_Icc.mp hzI
    have hxl : x ≤ y := by omega
    have hyl : y ≤ z := by omega
    have hdpos : 0 < y - x := by omega
    have hstep : y - x = z - y := by omega
    have hprog : ∀ i < 4, f (x + i * (y - x)) = f x := by
      intro i hi
      interval_cases i
      · simp
      · have : x + 1 * (y - x) = y := by omega
        rw [this]; exact hsum
      · have : x + 2 * (y - x) = z := by omega
        rw [this]; exact hsum.symm.trans hsum
      · have hfx : f x = f z := hsum.symm.trans hsum
        have hmid : x + 3 * (y - x) = z + (y - x) := by omega
        rw [hmid]
        have := hfx
        omega
    exact hno ⟨x, y - x, hdpos, hprog⟩
  · simp
