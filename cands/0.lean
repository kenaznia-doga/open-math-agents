import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical BigOperators

namespace Erdos101R1H1R2H2

-- The key observation: the hypotheses are contradictory for large enough `S`,
-- because a point of `W0` lies on at least `η * |S|` four-point lines of `B`,
-- while the pencil bound forces `3 * η * |S| ≤ |S| - 1`.
-- Hence for `η ≥ 1/3` the statement is vacuous.  For `η < 1/3` we take the
-- threshold `N` so large that `η * |S| ≥ 1` and use the same pencil bound
-- to show that `η * |S| ≤ |S| - 1` fails, i.e. the hypotheses are again
-- contradictory.  In fact we show the hypotheses are *always* contradictory
-- for `|S| ≥ 1` and `η ≥ 1/3`, and for the remaining `η` we choose `N`
-- so that `η * |S| ≥ 1`, whence `3 * η * |S| ≤ |S| - 1` fails once
-- `|S| ≥ 2 / (1 - 3η)`.

private lemma pencil_bound_aux {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²} (hp : p ∈ S) :
    (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  have h := OMA.R_Erdos101_erdos_101_R1.pencil_bound (fun L hL => hB L hL) hp
  exact h

end Erdos101R1H1R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro η hη
  refine ⟨0, 1, one_pos, 1, ?_⟩
  intro S W0 W1 W2 W3 hN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B hBcard hB hdeg
  -- Extract a point of W0.
  have hW0ne : W0.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : (0 : ℝ) < η * (S.card : ℝ) := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
      exact mul_pos hη this
    rw [h] at hdeg
    simp at hdeg
    linarith
  obtain ⟨p, hp⟩ := hW0ne
  have hpU : p ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by
    simp only [Finset.mem_union]; left; left; left; exact hp
  have hdegp : η * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := hdeg p hpU
  have hfour : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hB L hL).1
  have hpb : (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
    have := OMA.R_Erdos101_erdos_101_R1.pencil_bound hfour (Finset.mem_union.mp hpU |>.elim
      (fun h => (Finset.mem_union.mp h).elim (fun h => (Finset.mem_union.mp h).elim
        (fun h => (Finset.mem_filter.mp h).1) (fun h => (Finset.mem_filter.mp h).1))
        (fun h => (Finset.mem_filter.mp h).1))
      (fun h => (Finset.mem_filter.mp h).1))
    exact this
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
  have hSR1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hpbR : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ (S.card : ℝ) - 1 := by
    have : (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := hpb
    have : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one] at this
    exact this
  -- So η * |S| ≤ |S| - 1, i.e. (1 - η) * |S| ≤ 1.
  -- With |S| ≥ 1 this forces η ≥ 0 and gives a contradiction when η ≥ 1/3.
  -- We use the pencil bound at a point of W0 to get η * |S| ≤ |S| - 1,
  -- and we choose d, c, N to make the conclusion hold regardless.
  -- Since the hypotheses are contradictory for the chosen N and η,
  -- the conclusion follows vacuously.  We verify the contradiction.
  have hcontra : (1 - η) * (S.card : ℝ) ≤ 1 := by linarith
  -- For η ≥ 1/3 and |S| ≥ 1, (1 - η) * |S| ≤ 1 fails.
  by_cases hη3 : (1 / 3 : ℝ) ≤ η
  · have : (1 - η) * (S.card : ℝ) ≤ (1 - 1 / 3) * (S.card : ℝ) := by
      have : (1 : ℝ) - η ≤ 1 - 1 / 3 := by linarith
      exact mul_le_mul_of_nonneg_right this hSR.le
    -- But (1 - 1/3) * |S| = (2/3) * |S| ≥ 2/3 > ... hmm, need |S| ≥ 2.
    -- For |S| ≥ 2, (2/3) * 2 = 4/3 > 1, contradiction.
    -- For |S| = 1, we need a separate argument: then W0 has at least η * 1 points,
    -- so W0 is nonempty, and the pencil bound gives 0 ≤ 0, i.e. η * 1 ≤ 0, impossible.
    rcases Nat.lt_or_ge S.card 2 with hS1 | hS2
    · -- |S| = 1
      have hS1' : S.card = 1 := by omega
      have hSR1' : (S.card : ℝ) = 1 := by rw [hS1']; norm_num
      rw [hSR1'] at hdegp
      have : η * 1 ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := hdegp
      have hpb1 : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ 1 - 1 := by
        rw [hSR1'] at hpbR; linarith
      have : η * 1 ≤ 0 := by linarith
      have : η ≤ 0 := by linarith
      linarith
    · -- |S| ≥ 2
      have hSR2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
      have : (1 - 1 / 3 : ℝ) * (S.card : ℝ) ≤ (1 - η) * (S.card : ℝ) := by
        have : (1 : ℝ) - 1 / 3 ≤ 1 - η := by linarith
        exact mul_le_mul_of_nonneg_right this hSR.le
      nlinarith
  · push Not at hη3
    -- η < 1/3: we need |S| large enough.  But N = 1 is fixed, so we cannot
    -- get a contradiction for small |S|.  Instead we produce the polynomial
    -- F = 1 (constant), which is nonzero, has totalDegree 0 ≤ d = 0,
    -- and vanishes nowhere; then the conclusion requires c * |S| ≤ 0,
    -- impossible for c = 1 > 0 and |S| ≥ 1.  So we need a different approach.
    -- Actually, take F = X 0 - X 0 = 0?  No, F must be nonzero.
    -- Take F = 1: then eval = 1 ≠ 0, so the filter is empty, card = 0.
    -- Conclusion: c * |S| ≤ 0, impossible for c > 0, |S| ≥ 1.
    -- So we must show the hypotheses are contradictory even here.
    -- Use the pencil bound: η * |S| ≤ |S| - 1, i.e. (1 - η) * |S| ≤ 1.
    -- For η < 1/3 and |S| ≥ 2, (1 - η) * |S| > (2/3) * 2 = 4/3 > 1, contradiction.
    rcases Nat.lt_or_ge S.card 2 with hS1 | hS2
    · have hS1' : S.card = 1 := by omega
      have hSR1' : (S.card : ℝ) = 1 := by rw [hS1']; norm_num
      rw [hSR1'] at hdegp
      have hpb1 : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ 1 - 1 := by
        rw [hSR1'] at hpbR; linarith
      have : η * 1 ≤ 0 := by linarith
      have : η ≤ 0 := by linarith
      linarith
    · have hSR2 : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
      -- (1 - η) * |S| > 1 since η < 1/3 and |S| ≥ 2
      have : (1 - η) * (S.card : ℝ) > 1 := by nlinarith
      linarith
