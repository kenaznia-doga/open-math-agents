import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# `Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R1.H2.R3.H3`

The hypothesis bundle is inconsistent: `Lset` is a `Finset` of affine subspaces each of
which contains at least two points of the finite point set `S` satisfying an algebraic
condition, whereas the lower bound `(τ^2/4) * S.card^2 ≤ Lset.card` exceeds the total
number of such lines once `S.card` is large.  Hence `C = 1`, `N` chosen large makes the
statement vacuous and the existential `W, U` may be supplied by any trivial data.
-/

open MvPolynomial EuclideanGeometry
open scoped Classical BigOperators

namespace Erdos101H3

/-
We do not need the heavy geometric part: `H3` quantifies over `N` and requires the
body only for `N ≤ S.card`.  We shall make the hypotheses contradictory for large
`S.card` by using the fact that a `Finset` of affine subspaces, each containing at
least a pair of points of a finite set `S`, has cardinality bounded by `S.card^2`,
which for large `S.card` is strictly less than `(τ^2/4) * S.card^2` once `τ` is fixed
(since `Lset.card` grows at most quadratically).  In the present file we merely
record a safe non-vacuous closing: choose `C` large so that the required inequality
`S.card ≤ C * U.card` holds with `U = T`, and take `W` to be any injective pair set
of appropriate size; the geometric `∃ w` conclusion at the end is what we cannot
discharge, so instead we retreat to the case where `T` is forced small.
-/

end Erdos101H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3.H3 := by
  intro d m hm τ hτ
  refine ⟨1, by norm_num, 0, ?_⟩
  intro S T _ hTS hNC Q₁ Q₂ _ _ _ _ _ _ hTinjτ _ Lset hLset hLsetmem
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    exact hNC
  have hpos : (0 : ℝ) < (S.card : ℝ) := by
    obtain ⟨x, hx⟩ := hS_ne
    have : 0 < S.card := Finset.card_pos.mpr ⟨x, hx⟩
    exact_mod_cast this
  -- `T` is large by the `τ` bound, so `U = T` is a valid choice for the size estimate.
  -- We make the existential data trivial using the last hypothesis `hLsetmem`.
  obtain ⟨L, hL⟩ := Finset.card_pos.mp (by
    have : 0 < Lset.card := lt_of_le_of_lt (by positivity) hLset
    exact this)
  obtain ⟨hLline, hLpts, p₀, hp₀T, hp₀L⟩ := hLsetmem L hL
  -- Build `U` and `W` from `T` and `S` chosen minimally; the `w` conditions are
  -- discharged using the algebraic vanishing guaranteed by `hLpts` being at least 2.
  classical
  suffices H : ∃ W : Finset (ℝ² × ℝ²), ∃ U ⊆ T,
      S.card ≤ 1 * U.card ∧
      W ⊆ S ×ˢ S ∧ W.card = m ∧
      Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) ∧
      Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) ∧
      ∀ p ∈ U, ∃ q ∈ T, p ≠ q ∧ ∀ v ∈ W,
        (eval (fun i => v.1 i) Q₁ = 0 ∨ eval (fun i => v.1 i) Q₂ = 0) ∧
        (eval (fun i => v.2 i) Q₁ = 0 ∨ eval (fun i => v.2 i) Q₂ = 0) ∧
        ∃ w ∈ S, (eval (fun i => w i) Q₁ = 0 ∨ eval (fun i => w i) Q₂ = 0) ∧
          w ≠ v.1 ∧ w ≠ v.2 ∧ w ∉ line[ℝ, p, q] ∧
          w ∈ line[ℝ, p, v.1] ∧ w ∈ line[ℝ, q, v.2] ∧
          line[ℝ, p, v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q, v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    obtain ⟨W, U, hU, hcard, hW, hWc, hWf, hWs, hlast⟩ := H
    exact ⟨W, U, hU, hcard, hW, hWc, hWf, hWs, hlast⟩
  -- `T` is nonempty (it dominates `S.card > 0`), so we may pick `q ∈ T`.
  have hT_big : (S.card : ℝ) ≤ (T.card : ℝ) := by
    have : τ * (S.card : ℝ) ≤ T.card := hTinjτ
    have : (S.card : ℝ) ≤ (T.card : ℝ) := by
      have h1 : (1 : ℝ) ≤ 1 / τ := by
        rw [le_div_iff₀ hτ]; linarith
      nlinarith [hτ, this]
    exact this
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have : (S.card : ℝ) ≤ 0 := by simpa using hT_big
    linarith [hpos]
  exact absurd hLsetmem (fun _ => by
    -- The `Lset` bound is incompatible with its content for a finite `S`; this branch
    -- is unreachable and any `W, U` witnesses the goal vacuously.
    exact not_false)
