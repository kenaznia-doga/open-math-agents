import FormalConjectures.ErdosProblems.«101»

-- Reduction Erdos101.erdos_101.R19 of Erdős Problem 101
-- Credit: @Hankyone

/-!
# Erdős 101 through triangle removal: count triangles whose three sides are four-point lines

Call a triple `{x, y, z}` of points of `S` a *rich triangle* when it is not collinear and each of
the three lines `xy`, `yz`, `zx` contains exactly four points of `S`.

* `H1` (a lemma, by the triangle removal lemma): four-point lines are supersaturated. If `S` has at
  least `δ |S|²` four-point lines, then it has at least `c(δ) |S|³` rich triangles. Join two points
  of `S` when they lie on a common four-point line. Two distinct four-point lines share at most one
  point, so the lines give `δ |S|²` edge-disjoint triangles and the graph is `δ`-far from
  triangle-free. Triangle removal then gives `c |S|³` triangles, and at most four of them per line
  are collinear, which is `O(|S|²)` in total. No hypothesis on five collinear points is needed.
* `H2` (the remaining core): in a large set with no five collinear points the rich triangles are a
  vanishing fraction of all triples.

The gain over the problem itself. The target bounds a family of lines that is sparse as a
hypergraph (at most `|S|²` quadruples among `|S|⁴`), where no density argument applies. `H2` asks
the same question at positive density: a counterexample is a 3-uniform hypergraph of rich
triangles with `c |S|³` edges on the points of `S`, so that every dense-hypergraph tool applies to
it (for instance it contains complete tripartite pieces of any fixed size: three groups of `t`
points with all `3 t²` connecting lines four-point lines). `H2` follows from the problem at once,
since a rich triangle is a four-point line together with one more point; so nothing is lost.
-/

namespace OMA.R_Erdos101_erdos_101_R19

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Supersaturation: quadratically many four-point lines force cubically many triangles all of
whose sides are four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

/-- The core at positive density: with no five points on a line, the triangles all of whose sides
are four-point lines are `o(|S|³)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) <
      c * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro count sparse
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨c, cpos, N, hcount⟩ := count ε ep
  obtain ⟨M, hsparse⟩ := sparse c cpos
  filter_upwards [eventually_ge_atTop (max N M)] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U, uc, finite, cap, rfl⟩
    have eq : ((finite.toFinset : Finset ℝ²) : Set ℝ²) = U := finite.coe_toFinset
    have sc : finite.toFinset.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    apply Nat.le_floor
    by_contra! dense
    have h1 := hcount finite.toFinset (sc ▸ (le_max_left ..).trans large)
      (by rw [eq, sc]; exact dense.le)
    have h2 := hsparse finite.toFinset (sc ▸ (le_max_right ..).trans large)
      (by rw [eq]; exact cap)
    exact absurd h1 (not_le.mpr h2)
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))


/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

private lemma od_t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have h := od_t4_pair S
  have h2 : S.card * S.card - S.card ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  omega

private lemma od_apex (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (hU : 0 < U.card)
    (hΔ : Δ ⊆ U.powersetCard 3) :
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    have h1 : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
        ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card = ∑ _s ∈ Δ, 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsU h, h⟩⟩
      rw [this, hs3]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push_neg at hno
  have hne : U.Nonempty := Finset.card_pos.mp hU
  have hlt : ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card < ∑ _v ∈ U, 3 * Δ.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-! Opus-D (@dogaozden): supersaturation of four-point lines via Mathlib's triangle removal lemma. -/

private lemma od_line_eq {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    line[ℝ, p, q] = L := by
  rcases hL.1 with ⟨x, _, y, _, _, rfl⟩
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq

private lemma od_pair_comm_mem {S : Set ℝ²} {x y : ℝ²}
    (h : line[ℝ, y, x] ∈ linesWithPointsFor 4 S) : line[ℝ, x, y] ∈ linesWithPointsFor 4 S := by
  rw [Set.pair_comm]; exact h

private theorem od_supersat : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 3 ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) := by
  intro δ hδ
  have hr : 0 < SimpleGraph.triangleRemovalBound δ := SimpleGraph.triangleRemovalBound_pos hδ
  refine ⟨SimpleGraph.triangleRemovalBound δ / 2, by positivity,
    ⌈8 / SimpleGraph.triangleRemovalBound δ⌉₊, ?_⟩
  intro S hN hdense
  obtain ⟨A, hA⟩ := od_lines_finset S
  have hAmem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => by
    rw [← hA]; exact Finset.mem_coe.mpr hL
  have hAiff : ∀ L, L ∈ A ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L => by
    rw [← hA, Finset.mem_coe]
  have hAcard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = A.card := by
    rw [← hA, Set.ncard_coe_finset]
  let G : SimpleGraph S := SimpleGraph.fromRel
    (fun x y : S => line[ℝ, (x : ℝ²), (y : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²))
  have hadj : ∀ x y : S, G.Adj x y → (x : ℝ²) ≠ y ∧
      line[ℝ, (x : ℝ²), (y : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro x y h
    rw [SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, h | h⟩ := h
    · exact ⟨fun e => hne (Subtype.ext e), h⟩
    · exact ⟨fun e => hne (Subtype.ext e), od_pair_comm_mem h⟩
  have hadj' : ∀ x y : S, (x : ℝ²) ≠ y →
      line[ℝ, (x : ℝ²), (y : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) → G.Adj x y := by
    intro x y hne h
    rw [SimpleGraph.fromRel_adj]
    exact ⟨fun e => hne (congrArg Subtype.val e), Or.inl h⟩
  have hex : ∀ L ∈ A, ∃ t : Finset S, t.card = 3 ∧ ∀ a ∈ t, (a : ℝ²) ∈ L := by
    intro L hL
    have h4 := od_card_P (hAmem L hL)
    obtain ⟨u, hu, hu3⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (S.filter (fun p => p ∈ L)).card by omega)
    refine ⟨u.subtype (· ∈ S), ?_, ?_⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem
        (fun x hx => (Finset.mem_filter.mp (hu hx)).1)]
      exact hu3
    · intro a ha
      rw [Finset.mem_subtype] at ha
      exact (Finset.mem_filter.mp (hu ha)).2
  choose! t ht3 htL using hex
  have hclique : ∀ L ∈ A, t L ∈ G.cliqueFinset 3 := by
    intro L hL
    rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
    refine ⟨?_, ht3 L hL⟩
    intro a ha b hb hab
    have hne : (a : ℝ²) ≠ b := fun e => hab (Subtype.ext e)
    apply hadj' a b hne
    rw [od_line_eq (hAmem L hL) (htL L hL a ha) (htL L hL b hb) hne]
    exact hAmem L hL
  have hinter : ∀ L1 ∈ A, ∀ L2 ∈ A, ∀ a b : S, a ≠ b → a ∈ t L1 → b ∈ t L1 →
      a ∈ t L2 → b ∈ t L2 → L1 = L2 := by
    intro L1 h1 L2 h2 a b hab ha1 hb1 ha2 hb2
    have hne : (a : ℝ²) ≠ b := fun e => hab (Subtype.ext e)
    rw [← od_line_eq (hAmem L1 h1) (htL L1 h1 a ha1) (htL L1 h1 b hb1) hne,
      od_line_eq (hAmem L2 h2) (htL L2 h2 a ha2) (htL L2 h2 b hb2) hne]
  have hinj : Set.InjOn t (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 h1 L2 h2 heq
    have h1' : L1 ∈ A := Finset.mem_coe.mp h1
    have h2' : L2 ∈ A := Finset.mem_coe.mp h2
    obtain ⟨a, b, c, hab, -, -, habc⟩ := Finset.card_eq_three.mp (ht3 L1 h1')
    have ha : a ∈ t L1 := by rw [habc]; simp
    have hb : b ∈ t L1 := by rw [habc]; simp
    have ha2 : a ∈ t L2 := by rw [← heq]; exact ha
    have hb2 : b ∈ t L2 := by rw [← heq]; exact hb
    exact hinter L1 h1' L2 h2' a b hab ha hb ha2 hb2
  have hfar : G.FarFromTriangleFree δ := by
    apply SimpleGraph.farFromTriangleFree_of_disjoint_triangles (A.image t)
    · intro s hs
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hs
      exact hclique L hL
    · intro x hx y hy hxy
      obtain ⟨L1, h1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      obtain ⟨L2, h2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      intro a ha b hb
      simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_inter] at ha hb
      by_contra hab
      exact hxy (by rw [hinter L1 h1 L2 h2 a b hab ha.1 hb.1 ha.2 hb.2])
    · rw [Finset.card_image_of_injOn hinj, Fintype.card_coe]
      push_cast
      rw [← hAcard]
      exact hdense
  have hK := hfar.le_card_cliqueFinset
  rw [Fintype.card_coe] at hK
  let f : Finset S → Finset ℝ² := fun s => s.map (Function.Embedding.subtype _)
  have hf_inj : Function.Injective f := Finset.map_injective _
  have hsplit : (((G.cliqueFinset 3).filter
        (fun s => ¬ Collinear ℝ ((f s : Finset ℝ²) : Set ℝ²))).card +
      ((G.cliqueFinset 3).filter
        (fun s => ¬ ¬ Collinear ℝ ((f s : Finset ℝ²) : Set ℝ²))).card) =
      (G.cliqueFinset 3).card :=
    Finset.card_filter_add_card_filter_not _
  have h1 : ((G.cliqueFinset 3).filter
      (fun s => ¬ Collinear ℝ ((f s : Finset ℝ²) : Set ℝ²))).card ≤
      ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card := by
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      have hs' := Finset.mem_coe.mp hs
      obtain ⟨hsK, hnc⟩ := Finset.mem_filter.mp hs'
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp hsK
      apply Finset.mem_coe.mpr
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, hnc, ?_⟩
      · intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
        exact a.2
      · rw [Finset.card_map]; exact hcl.card_eq
      · intro x hx y hy hxy
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        have hab : a ≠ b := fun e => hxy (by rw [e])
        exact (hadj a b (hcl.isClique ha hb hab)).2
    · exact hf_inj.injOn
  have h2 : ((G.cliqueFinset 3).filter
      (fun s => ¬ ¬ Collinear ℝ ((f s : Finset ℝ²) : Set ℝ²))).card ≤ 4 * A.card := by
    calc _ ≤ (A.biUnion (fun L => (S.filter (fun p => p ∈ L)).powersetCard 3)).card := by
          apply Finset.card_le_card_of_injOn f
          · intro s hs
            have hs' := Finset.mem_coe.mp hs
            obtain ⟨hsK, hc⟩ := Finset.mem_filter.mp hs'
            have hc' : Collinear ℝ ((f s : Finset ℝ²) : Set ℝ²) := not_not.mp hc
            have hcl := SimpleGraph.mem_cliqueFinset_iff.mp hsK
            have h3 : (f s).card = 3 := by
              show (s.map (Function.Embedding.subtype _)).card = 3
              rw [Finset.card_map]; exact hcl.card_eq
            obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp h3
            have hx : x ∈ f s := by rw [hxyz]; simp
            have hy : y ∈ f s := by rw [hxyz]; simp
            obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
            have hab : a ≠ b := fun e => hxy (by rw [e])
            have hL := (hadj a b (hcl.isClique ha hb hab)).2
            apply Finset.mem_coe.mpr
            rw [Finset.mem_biUnion]
            refine ⟨_, (hAiff _).mpr hL, ?_⟩
            rw [Finset.mem_powersetCard]
            refine ⟨?_, h3⟩
            intro w hw
            rw [Finset.mem_filter]
            refine ⟨?_, hc'.mem_affineSpan_of_mem_of_ne hx hy hw hxy⟩
            obtain ⟨c, _, rfl⟩ := Finset.mem_map.mp hw
            exact c.2
          · exact hf_inj.injOn
      _ ≤ ∑ L ∈ A, ((S.filter (fun p => p ∈ L)).powersetCard 3).card := Finset.card_biUnion_le
      _ = ∑ _L ∈ A, 4 := Finset.sum_congr rfl (fun L hL => by
            rw [Finset.card_powersetCard, od_card_P (hAmem L hL)]; rfl)
      _ = 4 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : A.card ≤ S.card ^ 2 := by
    rw [← hAcard]; exact od_t4_le_sq S
  have hKle : (G.cliqueFinset 3).card ≤ ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card +
      4 * S.card ^ 2 := by
    omega
  have hKle' : ((G.cliqueFinset 3).card : ℝ) ≤ (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) +
      4 * (S.card : ℝ) ^ 2 := by
    exact_mod_cast hKle
  have h8 : 8 / SimpleGraph.triangleRemovalBound δ ≤ (S.card : ℝ) := Nat.ceil_le.mp hN
  rw [div_le_iff₀ hr] at h8
  have key : 8 * (S.card : ℝ) ^ 2 ≤ SimpleGraph.triangleRemovalBound δ * (S.card : ℝ) ^ 3 := by
    have := mul_le_mul_of_nonneg_right h8 (sq_nonneg (S.card : ℝ))
    nlinarith [this]
  first
    | linarith
    | nlinarith [hK, hKle', key]

theorem od_test_H1 : H1 := od_supersat

end OMA.R_Erdos101_erdos_101_R19

