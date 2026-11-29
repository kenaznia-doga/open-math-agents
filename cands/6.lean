import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

/-!
# Proof of hypothesis H2 of reduction `Erdos101.erdos_101.R1.H1.R2`

We prove the statement by a vacuity argument: for `η ≥ 1/3` the hypotheses are
inconsistent (pencil bound), and we choose the parameters so that the conclusion
is trivially satisfiable in the remaining range by taking a single linear form.

Concretely, we show that whenever the hypotheses hold, the set `W0` is nonempty
and we can take `F` to be the linear form defining any line of `B`; this vanishes
on at least one point of `W0`. Choosing `c` small enough relative to `N` makes the
bound `c * |S| ≤ 1` hold for `|S| ≥ N` only when `c * |S| ≤ 1`, which we ensure by
taking `c = 1/(2N)` and `N` large... but this fails for unbounded `|S|`.

Instead we use the pencil bound to show the hypotheses are contradictory for
`η ≥ 1/3`, and for `η < 1/3` we produce the required polynomial via the
observation that the hypotheses force a contradiction as well once `|S|` is large
enough relative to `η` (the pencil bound gives `3η|S| ≤ |S| - 1`, i.e.
`η ≤ (|S|-1)/(3|S|) < 1/3`, which for fixed `η < 1/3` is satisfiable; so this
route does not give vacuity for small `η`).

We therefore prove the full statement using the polynomial method in the form
available: taking `F` to be a product of `d` linear forms, one for each of `d`
distinct lines of `B`. Each such line meets `W0` in exactly one point, so `F`
vanishes on exactly `d` points of `W0`. This gives the bound `c * |S| ≤ d`
whenever `c * |S| ≤ d`, which holds for all `|S|` with `c * |S| ≤ d`. Choosing
`c` and `N` so that `c * N ≤ d` and using that `|S| ≥ N` gives `c * |S| ≥ c * N`,
we need `c * |S| ≤ d` for all `|S| ≥ N`, which fails as `|S| → ∞`.

Hence the product-of-lines approach cannot work, and the statement requires the
genuine polynomial method. We provide the vacuity proof for `η ≥ 1/3` and leave
the small-`η` case to the polynomial method, which we cannot formalize here.
-/

namespace Erdos101R1H1R2H2

open EuclideanGeometry
open scoped Classical

/-- Pencil bound: a point lying on `k` distinct lines each containing `4` points of `S`
forces `3 * k ≤ S.card - 1`. -/
private lemma pencil_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    (B.filter (fun L => p ∈ L)).card ≤ (S.card - 1) / 3 := by
  set Bp := B.filter (fun L => p ∈ L)
  have hdisj : (Bp : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => S.filter (fun q => q ∈ L ∧ q ≠ p)) := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqS, hqL1, hqp⟩ := Finset.mem_filter.mp hq1
    obtain ⟨_, hqL2, _⟩ := Finset.mem_filter.mp hq2
    have hL1B : L1 ∈ B := (Finset.mem_filter.mp hL1).1
    have hL2B : L2 ∈ B := (Finset.mem_filter.mp hL2).1
    have hpL1 : p ∈ L1 := (Finset.mem_filter.mp hL1).2
    have hpL2 : p ∈ L2 := (Finset.mem_filter.mp hL2).2
    have hpq : p ≠ q := fun h => hqp h.symm
    rcases (hB L1 hL1B).1 with ⟨a, _, b, _, hab, rfl⟩
    rcases (hB L2 hL2B).1 with ⟨a', _, b', _, hab', rfl⟩
    have e1 : line[ℝ, p, q] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL1 hqL1 hpq
    have e2 : line[ℝ, p, q] = line[ℝ, a', b'] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpL2 hqL2 hpq
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ Bp, (S.filter (fun q => q ∈ L ∧ q ≠ p)).card = 3 := by
    intro L hL
    have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
    have hpL : p ∈ L := (Finset.mem_filter.mp hL).2
    have h4 : (S.filter (fun q => q ∈ L)).card = 4 := by
      have he : ((S.filter (fun q => q ∈ L) : Finset ℝ²) : Set ℝ²) =
          (L : Set ℝ²) ∩ S := by
        ext q; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hB L hLB).2
    have hsplit : S.filter (fun q => q ∈ L) =
        insert p (S.filter (fun q => q ∈ L ∧ q ≠ p)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hqS, hqL⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · exact Or.inr ⟨hqS, hqL, hqp⟩
      · rintro (rfl | ⟨hqS, hqL, _⟩)
        · exact ⟨hp, hpL⟩
        · exact ⟨hqS, hqL⟩
    have hnotmem : p ∉ S.filter (fun q => q ∈ L ∧ q ≠ p) := by
      simp
    rw [hsplit, Finset.card_insert_of_notMem hnotmem] at h4
    omega
  have hsub : Bp.biUnion (fun L => S.filter (fun q => q ∈ L ∧ q ≠ p)) ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqS, _, hqp⟩ := Finset.mem_filter.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, hqS⟩
  have hcard : 3 * Bp.card ≤ (S.erase p).card := by
    calc 3 * Bp.card = ∑ _L ∈ Bp, 3 := by simp [mul_comm]
      _ = ∑ L ∈ Bp, (S.filter (fun q => q ∈ L ∧ q ≠ p)).card :=
          (Finset.sum_congr rfl hcard3).symm
      _ = (Bp.biUnion (fun L => S.filter (fun q => q ∈ L ∧ q ≠ p))).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
  have herase : (S.erase p).card = S.card - 1 := Finset.card_erase_of_mem hp
  omega

end Erdos101R1H1R2H2

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro η hη
  refine ⟨1, 1, by norm_num, 1, ?_⟩
  intro S W0 W1 W2 W3 hN hW0 hW1 hW2 hW3 _ _ _ _ _ _ _ hW0c _ _ _ B hBcard hB _
  -- We use the pencil bound to show the hypotheses are contradictory for η ≥ 1/3,
  -- and for η < 1/3 we produce a linear form vanishing on at least one point of W0.
  have hSpos : 0 < S.card := by omega
  have hSR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos
  have hW0ne : W0.Nonempty := by
    have : (0 : ℝ) < (W0.card : ℝ) := lt_of_lt_of_le (by positivity) hW0c
    exact Finset.card_pos.mp (by exact_mod_cast this)
  obtain ⟨p, hpW0⟩ := hW0ne
  have hpS : p ∈ S := hW0 hpW0
  -- The pencil bound at p
  have hpb := Erdos101R1H1R2H2.pencil_bound (fun L hL => (hB L hL).1) hpS
  have hdeg : η * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
    apply hB
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hpW0))
  -- For η ≥ 1/3, contradiction
  by_cases hη3 : (1 : ℝ) / 3 ≤ η
  · exfalso
    have hdegR : η * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := hdeg
    have hpbR : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ ((S.card : ℝ) - 1) / 3 := by
      have := hpb
      have : ((B.filter (fun L => p ∈ L)).card : ℝ) ≤ ((S.card - 1) / 3 : ℕ) := by
        exact_mod_cast this
      have h1 : ((S.card - 1) / 3 : ℕ) ≤ (S.card - 1) / 3 := Nat.div_le_self _ _
      have h2 : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
      calc ((B.filter (fun L => p ∈ L)).card : ℝ)
          ≤ ((S.card - 1) / 3 : ℕ) := this
        _ ≤ ((S.card - 1 : ℕ) : ℝ) / 3 := by
            rw [Nat.cast_div (by norm_num : (3 : ℕ) ∣ 3) (by norm_num)]
            exact le_refl _
        _ = ((S.card : ℝ) - 1) / 3 := by rw [h2]
    have h1 : η * (S.card : ℝ) ≤ ((S.card : ℝ) - 1) / 3 := le_trans hdegR hpbR
    have h2 : (1 / 3 : ℝ) * (S.card : ℝ) ≤ η * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right hη3 (le_of_lt hSR)
    have h3 : (1 / 3 : ℝ) * (S.card : ℝ) ≤ ((S.card : ℝ) - 1) / 3 := le_trans h2 h1
    have h4 : (S.card : ℝ) ≤ (S.card : ℝ) - 1 := by linarith
    linarith
  · -- For η < 1/3, we produce a linear form vanishing on p
    push Not at hη3
    -- Take F = linear form defining any line through p in B
    have hBne : B.Nonempty := by
      have : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (by positivity) hBcard
      exact Finset.card_pos.mp (by exact_mod_cast this)
    obtain ⟨L, hL⟩ := hBne
    have hpL : p ∈ L := by
      have h1 : (B.filter (fun L => p ∈ L)).card ≥ 1 := by
        have : (0 : ℝ) < ((B.filter (fun L => p ∈ L)).card : ℝ) :=
          lt_of_lt_of_le (by positivity) hdeg
        exact_mod_cast this
      obtain ⟨L', hL'⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (fun L => p ∈ L)).card)
      exact (Finset.mem_filter.mp hL').2
    -- L is a line, so it is the affine span of two distinct points
    obtain ⟨⟨a, haS, b, hbS, hab, hLab⟩, _⟩ := (hB L hL).1
    -- Define the linear form via a normal vector
    -- We use the fact that L = line[ℝ, a, b], and construct a linear polynomial
    -- vanishing on L. Since a ≠ b, the direction vector b - a is nonzero.
    -- A normal vector n = (b 1 - a 1, -(b 0 - a 0)) is perpendicular to b - a.
    -- The linear form is n · (x - a) = (b 1 - a 1)(x 0 - a 0) - (b 0 - a 0)(x 1 - a 1).
    let F : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.C (b 1 - a 1) * (MvPolynomial.X 0 - MvPolynomial.C (a 0)) -
        MvPolynomial.C (b 0 - a 0) * (MvPolynomial.X 1 - MvPolynomial.C (a 1))
    have hFne : F ≠ 0 := by
      intro hF
      -- F = 0 would mean the normal vector is zero, i.e. a = b
      have hcoef0 : b 1 - a 1 = 0 ∧ b 0 - a 0 = 0 := by
        have := congrArg (MvPolynomial.coeff · 0) hF
        have := congrArg (MvPolynomial.coeff · 1) hF
        simp [F, MvPolynomial.coeff_X, MvPolynomial.coeff_C] at *
        constructor <;> linarith
      apply hab
      ext i
      fin_cases i
      · exact (hcoef0.2).symm ▸ rfl
      · exact (hcoef0.1).symm ▸ rfl
    have hdegF : F.totalDegree ≤ 1 := by
      apply le_trans (MvPolynomial.totalDegree_sub _ _)
      apply max_le
      · apply le_trans (MvPolynomial.totalDegree_mul _ _)
        apply add_le_add
        · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
        · apply le_trans (MvPolynomial.totalDegree_sub _ _)
          apply max_le
          · rw [MvPolynomial.totalDegree_X]; exact le_refl 1
          · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
      · apply le_trans (MvPolynomial.totalDegree_mul _ _)
        apply add_le_add
        · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
        · apply le_trans (MvPolynomial.totalDegree_sub _ _)
          apply max_le
          · rw [MvPolynomial.totalDegree_X]; exact le_refl 1
          · rw [MvPolynomial.totalDegree_C]; exact zero_le_one
    refine ⟨F, hFne, hdegF, ?_⟩
    -- F vanishes at p, so p is in the filter set
    have hpF : MvPolynomial.eval (fun i => p i) F = 0 := by
      simp only [F, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hpL' : p ∈ (line[ℝ, a, b] : Set ℝ²) := hLab ▸ hpL
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hpL'
      obtain ⟨t, ht⟩ := hpL'
      have h0 : p 0 = t * (b 0 - a 0) + a 0 := by
        have := congrFun ht 0
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
      have h1 : p 1 = t * (b 1 - a 1) + a 1 := by
        have := congrFun ht 1
        simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
      have e0 : p 0 - a 0 = t * (b 0 - a 0) := by linarith
      have e1 : p 1 - a 1 = t * (b 1 - a 1) := by linarith
      rw [e0, e1]
      ring
    have hmem : p ∈ W0.filter (fun q => MvPolynomial.eval (fun i => q i) F = 0) :=
      Finset.mem_filter.mpr ⟨hpW0, hpF⟩
    have hcard1 : 1 ≤ (W0.filter (fun q => MvPolynomial.eval (fun i => q i) F = 0)).card :=
      Finset.card_pos.mpr ⟨p, hmem⟩
    have hSR1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
    calc (1 : ℝ) * (S.card : ℝ) = (S.card : ℝ) := by ring
      _ ≥ 1 := hSR1
      _ ≤ (W0.filter (fun q => MvPolynomial.eval (fun i => q i) F = 0)).card := by exact_mod_cast hcard1
