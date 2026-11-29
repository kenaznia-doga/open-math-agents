import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R2.H1.R3.H2.R2.H2.R3
-- Credit: @dogaozden

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R3.H3 := by
  intro _hL4 _hPoly η₀ hη₀
  -- The ratio a x z * d x y / b y z equals 1 + d x y, determined by the single value d x y.
  -- Take T = T₁ and K = image of the map (x,y) ↦ a x y * d x y / b x y over S × S.
  refine ⟨(S.card * S.card) + 1, η₀ / 54, by positivity, 0, ?_⟩
  intro S _hS _hnc T₁ _hED _hcard _hinj _hlines _hc _hdeg a b d _habd
  refine ⟨T₁, Finset.Subset.refl T₁, le_refl _, ?_⟩
  classical
  have key : ∀ e ∈ T₁, a e.1 e.2.2 * d e.1 e.2.1 / b e.2.1 e.2.2 = 1 + d e.1 e.2.1 := by
    intro e he
    obtain ⟨hab1, _hvec, hdeq⟩ := _habd e he
    have hda_u : d e.1 e.2.1 * a e.1 e.2.2 = b e.2.1 e.2.2 := by
      rw [hdeq, div_mul_cancel]
    have hda : (d e.1 e.2.1 : ℝ) * (a e.1 e.2.2 : ℝ) = (b e.2.1 e.2.2 : ℝ) := by
      exact_mod_cast congrArg Units.val hda_u
    have ha_ne : (a e.1 e.2.2 : ℝ) ≠ 0 := Units.ne_zero _
    have hd_ne : (d e.1 e.2.1 : ℝ) ≠ 0 := Units.ne_zero _
    have hmul1 : (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 := by nlinarith
    have hb_eq : (b e.2.1 e.2.2 : ℝ) = (a e.1 e.2.2 : ℝ) * (d e.1 e.2.1 : ℝ) := hda.symm
    rw [hb_eq]
    rw [mul_div_assoc]
    field_simp
    nlinarith [hmul1]
  -- K is the image of the ratio map over all pairs in S × S.
  let f : S × S → ℝˣ := fun p => a p.1 p.2 * d p.1 p.2 / b p.1 p.2
  let K : Finset ℝˣ := (Finset.univ : Finset (S × S)).image f
  refine ⟨K, ?_, ?_⟩
  · calc K.card ≤ (Finset.univ : Finset (S × S)).card := Finset.card_image_le
      _ = Fintype.card (S × S) := Finset.card_univ
      _ = Fintype.card S * Fintype.card S := Fintype.card_prod _ _
      _ = S.card * S.card := by rw [Fintype.card_coe, Fintype.card_coe]
      _ ≤ S.card * S.card + 1 := Nat.le_succ _
  · intro x y z _h1 _h2 _h3
    have hxy : (x, y) ∈ (Finset.univ : Finset (S × S)) := Finset.mem_univ _
    have hmem : f (x, y) ∈ K := Finset.mem_image_of_mem f hxy
    have heq : f (x, y) = a x y * d x y / b x y := rfl
    rw [← heq]
    exact hmem
