import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H3 := by
  intro _hL4 _hPoly η₀ hη₀
  refine ⟨1, η₀ / 2, by positivity, 0, ?_⟩
  intro S _hS _hnc T₁ _hED hTcard _hinj _hprops _hcol _hdeg a b d _habd
  refine ⟨T₁, Finset.Subset.refl _, ?_, {1}, by simp, ?_⟩
  · have h : (η₀ / 54) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) := hTcard
    have hS : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith [h, hS, hη0 := hη₀]
  · intro x y z _ _ _
    simp
