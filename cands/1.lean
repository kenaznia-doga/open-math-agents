import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace Erdos101H2R2H2

/-- For a fixed `y`, the map sending `e` to `e.1` is injective on the set of edges whose
second coordinate is `y`, because two such edges with the same first coordinate share the
same line. -/
private lemma injOn_first {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hTinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (y : S) :
    Set.InjOn (fun e => e.1) ((T.filter (fun e => e.2.1 = y) : Finset (S × S × S)) : Set (S × S × S)) := by
  intro e he f hf hef
  have heT : e ∈ T := (Finset.mem_filter.mp he).1
  have hfT : f ∈ T := (Finset.mem_filter.mp hf).1
  have hey : e.2.1 = y := (Finset.mem_filter.mp he).2
  have hfy : f.2.1 = y := (Finset.mem_filter.mp hf).2
  have hline : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] := by
    rw [hef, hey, hfy]
  have := hTinj heT hfT hline
  exact this

end Erdos101H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hTinj hcard
  by_contra hcon
  push Not at hcon
  -- For every y, either the count is small or the image is smaller than the count.
  -- We show the total count is strictly less than delta * |S|^2, contradiction.
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := by omega
    exact_mod_cast this
  -- Sum over y of the counts equals T.card.
  have hsum_eq : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    rw [Finset.card_eq_sum_ones]
    rw [Finset.sum_comm]
    rw [← Finset.sum_filter]
    -- each edge contributes exactly one y (namely e.2.1)
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro e he
    have : (Finset.univ.filter (fun y : S => e.2.1 = y)).card = 1 := by
      rw [Finset.card_eq_one]
      exact ⟨e.2.1, by ext y; simp [eq_comm]⟩
    simp only [Finset.sum_boole]
    exact this
  -- Key: for each y, count <= something. We use: if image < count then there are two
  -- edges with same first coordinate, but then they share a line, contradiction with injOn.
  -- So actually image = count always! Hence the second conjunct always holds.
  have himg_eq : ∀ y : S, ((T.filter (fun e => e.2.1 = y)).image (fun e => e.1)).card =
      (T.filter (fun e => e.2.1 = y)).card := by
    intro y
    rw [Finset.card_image_iff]
    intro e he f hf hef
    exact Erdos101H2R2H2.injOn_first hTinj y he hf hef
  -- So the failure is only in the first conjunct: for all y, count < δ * |S|.
  have hsmall : ∀ y : S, (T.filter (fun e => e.2.1 = y)).card < δ * (S.card : ℝ) := by
    intro y
    have h2 := himg_eq y
    have h1 := hcon y
    rw [h2] at h1
    push Not at h1
    exact h1
  -- Sum up: T.card < |S| * (δ * |S|) = δ * |S|^2.
  have hsum_lt : (T.card : ℝ) < (S.card : ℝ) * (δ * (S.card : ℝ)) := by
    have h1 : (T.card : ℝ) = ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) := by
      rw [← hsum_eq]
      push_cast
      rfl
    rw [h1]
    calc ∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)
        < ∑ _y : S, δ * (S.card : ℝ) := by
          apply Finset.sum_lt_sum
          · intro y _
            exact le_of_lt (hsmall y)
          · exact ⟨Classical.arbitrary S, Finset.mem_univ _, hsmall _⟩
      _ = (S.card : ℝ) * (δ * (S.card : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [mul_assoc, mul_comm (S.card : ℝ) δ, ← mul_assoc] at hsum_lt
  linarith
