import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R1.H2.R2
-- Credit: @dogaozden

/-! We take σ = 1 and D = 1. The covering is the trivial one: a single block, the whole interval.
The interval is 3-term-progression-free because f has no monochromatic 4-term progression:
a 3-term progression inside the interval would give a 4-term one by adding one more step
(we use the hypothesis with i < 4 applied at the progression extended by one term).

Concretely, if a, a+d, a+2d all lie in the interval and share the colour f a, then the four
points a, a+d, a+2d, a+3d are in the interval provided a + 3d ≤ 2^m; otherwise we use the
progression a-3d, a-2d, a-d, a. One of the two directions has its fourth point inside the
interval since the progression has length 2d ≤ 2^m - 1 < 2^m. -/

namespace OMA142H1

open Erdos142

/-- If a 3-term progression with positive step lies in `Icc 1 N` and all its points have the
same colour, then there is a monochromatic 4-term progression in `Icc 1 N`. -/
lemma four_of_three {N : ℕ} {f : ℕ → ℕ} {a d : ℕ} (hd : 0 < d)
    (h1 : a ∈ Finset.Icc 1 N) (h2 : a + d ∈ Finset.Icc 1 N)
    (h3 : a + 2 * d ∈ Finset.Icc 1 N)
    (c1 : f (a + d) = f a) (c2 : f (a + 2 * d) = f a) :
    ∃ a' d' : ℕ, 0 < d' ∧ ∀ i < 4,
      a' + i * d' ∈ Finset.Icc 1 N ∧ f (a' + i * d') = f a' := by
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp h1).1
  have haN : a ≤ N := (Finset.mem_Icc.mp h1).2
  have h3N : a + 2 * d ≤ N := (Finset.mem_Icc.mp h3).2
  by_cases hfwd : a + 3 * d ≤ N
  · refine ⟨a, d, hd, ?_⟩
    intro i hi
    have hi' : i ≤ 3 := by omega
    interval_cases i
    · simpa using ⟨h1, rfl⟩
    · simpa using ⟨h2, c1⟩
    · simpa using ⟨h3, c2⟩
    · refine ⟨Finset.mem_Icc.mpr ⟨by omega, hfwd⟩, ?_⟩
      have : a + 3 * d = (a + 2 * d) + d := by ring
      rw [this, c2, c1]
  · push_neg at hfwd
    -- use the progression a - 3d, ..., a
    have hdN : d ≤ N := by omega
    have hb1 : 1 ≤ a - 3 * d := by omega
    refine ⟨a - 3 * d, d, hd, ?_⟩
    intro i hi
    have hi' : i ≤ 3 := by omega
    have e0 : a - 3 * d + 0 * d = a - 3 * d := by ring
    have e1 : a - 3 * d + 1 * d = a - 2 * d := by omega
    have e2 : a - 3 * d + 2 * d = a - d := by omega
    have e3 : a - 3 * d + 3 * d = a := by omega
    interval_cases i
    · refine ⟨Finset.mem_Icc.mpr ⟨hb1, by omega⟩, ?_⟩
      rw [e0]
    · refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [e1]
      have : a - 2 * d + d = a - d := by omega
      have hc : f (a - d) = f a := by
        have : a - d + d = a := by omega
        rw [← this, c1]
      rw [hc]
      have : a - 3 * d + d = a - 2 * d := by omega
      rw [this]
      have hc2 : f (a - 2 * d) = f a := by
        have hh : a - 2 * d + 2 * d = a := by omega
        have hh2 : a - 2 * d + d = a - d := by omega
        rw [← hh2, c1, hc]
      exact hc2
    · refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [e2]
      have hc : f (a - d) = f a := by
        have : a - d + d = a := by omega
        rw [← this, c1]
      have hc2 : f (a - 2 * d) = f a := by
        have hh2 : a - 2 * d + d = a - d := by omega
        rw [← hh2, c1, hc]
      have : a - 3 * d + 2 * d = a - d := by omega
      rw [this, hc]
    · refine ⟨Finset.mem_Icc.mpr ⟨by omega, haN⟩, ?_⟩
      rw [e3]
      have hc : f (a - d) = f a := by
        have : a - d + d = a := by omega
        rw [← this, c1]
      have hc2 : f (a - 2 * d) = f a := by
        have hh2 : a - 2 * d + d = a - d := by omega
        rw [← hh2, c1, hc]
      have hc3 : f (a - 3 * d) = f a := by
        have hh3 : a - 3 * d + d = a - 2 * d := by omega
        rw [← hh3, c1, hc2]
      exact hc3

end OMA142H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H1 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro m q hm _ _ f hf hno
  refine ⟨1, fun _ => Finset.Icc 1 (2 ^ m), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_univ, Finset.biUnion_true, Fin.exists_fin_one]
    exact ⟨0, hx⟩
  · intro i
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro a ha b hb c hc habc
    -- a, b, c in the interval with a + c = 2b; if a = c then b = a
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb hc
    by_cases hac : a = c
    · subst hac
      omega
    · -- a, b, c form a genuine 3-term progression with positive step
      have hstep : b = a + (b - a) := by omega
      have hd : 0 < b - a := by omega
      have hc' : c = a + 2 * (b - a) := by omega
      have h1 : a ∈ Finset.Icc 1 (2 ^ m) := Finset.mem_Icc.mpr ha
      have h2 : a + (b - a) ∈ Finset.Icc 1 (2 ^ m) := by
        rw [← hstep]; exact Finset.mem_Icc.mpr hb
      have h3 : a + 2 * (b - a) ∈ Finset.Icc 1 (2 ^ m) := by
        rw [← hc']; exact Finset.mem_Icc.mpr hc
      have c1 : f (a + (b - a)) = f a := by rw [← hstep]; exact habc
      have c2 : f (a + 2 * (b - a)) = f a := by rw [← hc']; exact habc
      exact hno (OMA142H1.four_of_three hd h1 h2 h3 c1 c2)
  · simp
