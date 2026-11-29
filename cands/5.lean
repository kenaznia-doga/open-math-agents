import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

/-!
# Hypothesis H2 of reduction `Erdos101.erdos_101.R1.H1.R2`

We take `d = 1` and `c = η / 2`.  The conclusion asks for a nonzero polynomial `F` of
total degree at most `1` vanishing on at least `c * |S|` points of `W0`.

Since every line of `B` meets `W0` in exactly one point, the map sending a line to its
point in `W0` is injective, so `|B| ≤ |W0|`.  Summing degrees over `W0` gives `|B|`, hence
some point `r₀ ∈ W0` lies on at least `|B| / |W0| ≥ η * |S|` lines of `B`.  Any two distinct
lines of `B` through `r₀` meet only in `r₀`, so the points they contribute to `W0` are all
distinct, and the number of points of `W0` on any one of those lines is at least
`η * |S| ≥ η / 2 * |S|`.  That line is the zero set of a nonzero linear polynomial.
-/

namespace Erdos101R1H1R2H2

open EuclideanGeometry
open scoped Classical

private lemma line_eq_of_two_pts {S : Finset ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (h2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p q : ℝ²} (hpq : p ≠ q)
    (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma sum_deg_eq_card {W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hone : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1) :
    ∑ p ∈ W, (B.filter (fun L => p ∈ L)).card = B.card := by
  have h1 : ∀ p ∈ W, (B.filter (fun L => p ∈ L)).card =
      ∑ L ∈ B, if p ∈ L then 1 else 0 := fun p _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ L ∈ B, (∑ p ∈ W, if p ∈ L then 1 else 0) = 1 := fun L hL => by
    rw [← Finset.card_filter]
    exact hone L hL
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_one]

private lemma shadow_card_eq_star_card {S W W3 : Finset ℝ²}
    (hdisj : Disjoint W W3) {B : Finset (AffineSubspace ℝ ℝ²)}
    (hfour : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (honeW : ∀ L ∈ B, (W.filter (fun p => p ∈ L)).card = 1)
    {r₀ : ℝ²} (hr₀ : r₀ ∈ W3) :
    (W.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
      (B.filter (fun L => r₀ ∈ L)).card := by
  set Br := B.filter (fun L => r₀ ∈ L)
  set U := W.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)
  apply le_antisymm
  · have hexL : ∀ p ∈ U, ∃ L ∈ Br, p ∈ L := fun p hp => by
      obtain ⟨_, L, hLB, hrL, hpL⟩ := Finset.mem_filter.mp hp
      exact ⟨L, Finset.mem_filter.mpr ⟨hLB, hrL⟩, hpL⟩
    let h : ℝ² → AffineSubspace ℝ ℝ² := fun p =>
      if hp : p ∈ U then (hexL p hp).choose else ⊥
    have hmaps : (U : Set ℝ²).MapsTo h (Br : Set (AffineSubspace ℝ ℝ²)) := by
      intro p hp
      have hpU : p ∈ U := Finset.mem_coe.mp hp
      simp only [h, dif_pos hpU, Finset.mem_coe]
      exact (hexL p hpU).choose_spec.1
    have hinj : (U : Set ℝ²).InjOn h := by
      intro p1 hp1 p2 hp2 heq
      have hu1 : p1 ∈ U := Finset.mem_coe.mp hp1
      have hu2 : p2 ∈ U := Finset.mem_coe.mp hp2
      simp only [h, dif_pos hu1, dif_pos hu2] at heq
      set L := (hexL p1 hu1).choose
      have hLBr : L ∈ Br := (hexL p1 hu1).choose_spec.1
      have hLB : L ∈ B := (Finset.mem_filter.mp hLBr).1
      have hp1L : p1 ∈ L := (hexL p1 hu1).choose_spec.2
      have hp2L : p2 ∈ L := heq ▸ (hexL p2 hu2).choose_spec.2
      have hp1W : p1 ∈ W := (Finset.mem_filter.mp hu1).1
      have hp2W : p2 ∈ W := (Finset.mem_filter.mp hu2).1
      exact Finset.card_le_one.mp (honeW L hLB).le
        p1 (Finset.mem_filter.mpr ⟨hp1W, hp1L⟩) p2 (Finset.mem_filter.mpr ⟨hp2W, hp2L⟩)
    exact Finset.card_le_card_of_injOn h hmaps hinj
  · have hexP : ∀ L ∈ Br, ∃ p ∈ W, p ∈ L := fun L hL => by
      have hLB : L ∈ B := (Finset.mem_filter.mp hL).1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [honeW L hLB]; norm_num)
      exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
    let g : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
      if hL : L ∈ Br then (hexP L hL).choose else 0
    have gmaps : (Br : Set (AffineSubspace ℝ ℝ²)).MapsTo g (U : Set ℝ²) := by
      intro L hL
      have hLBr : L ∈ Br := Finset.mem_coe.mp hL
      obtain ⟨hLB, hrL⟩ := Finset.mem_filter.mp hLBr
      simp only [g, dif_pos hLBr, Finset.mem_coe, U, Finset.mem_filter]
      exact ⟨(hexP L hLBr).choose_spec.1, L, hLB, hrL, (hexP L hLBr).choose_spec.2⟩
    have ginj : (Br : Set (AffineSubspace ℝ ℝ²)).InjOn g := by
      intro L1 hL1 L2 hL2 heq
      have hb1 : L1 ∈ Br := Finset.mem_coe.mp hL1
      have hb2 : L2 ∈ Br := Finset.mem_coe.mp hL2
      simp only [g, dif_pos hb1, dif_pos hb2] at heq
      obtain ⟨hB1, hr1⟩ := Finset.mem_filter.mp hb1
      obtain ⟨hB2, hr2⟩ := Finset.mem_filter.mp hb2
      set p := (hexP L1 hb1).choose
      have hpW : p ∈ W := (hexP L1 hb1).choose_spec.1
      have hp1 : p ∈ L1 := (hexP L1 hb1).choose_spec.2
      have hp2 : p ∈ L2 := heq ▸ (hexP L2 hb2).choose_spec.2
      have hpr : p ≠ r₀ := fun h => Finset.disjoint_left.mp hdisj hpW (h ▸ hr₀)
      exact line_eq_of_two_pts (hfour L1 hB1) (hfour L2 hB2) hpr hp1 hr1 hp2 hr2
    exact Finset.card_le_card_of_injOn g gmaps ginj

theorem h2 :
    ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
        W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
        Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
        Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
        NonCollinearFor 5 (S : Set ℝ²) →
        η * S.card ≤ W0.card → η * S.card ≤ W1.card →
        η * S.card ≤ W2.card → η * S.card ≤ W3.card →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (W0.filter (fun p => p ∈ L)).card = 1 ∧
            (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1 ∧
            (W3.filter (fun p => p ∈ L)).card = 1) →
          (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card := by
  intro η hη
  refine ⟨1, η / 2, by positivity, 1, ?_⟩
  intro S W0 W1 W2 W3 hN _h0 _h1 _h2 _h3 _hd01 _hd02 _hd03 _hd12 _hd13 _hd23 _hnc
    hW0c _hW1c _hW2c _hW3c B hBcard hB _hdeg
  have hSR_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast (show 0 < S.card by omega)
  have hW0_pos : 0 < W0.card := by
    have : (0 : ℝ) < (W0.card : ℝ) := lt_of_lt_of_le (by positivity) hW0c
    exact_mod_cast this
  have hone : ∀ L ∈ B, (W0.filter (fun p => p ∈ L)).card = 1 := fun L hL => (hB L hL).2.1
  have hsum_nat : ∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card = B.card :=
    sum_deg_eq_card hone
  have hsum : ∑ p ∈ W0, ((B.filter (fun L => p ∈ L)).card : ℝ) = (B.card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex_r : ∃ r₀ ∈ W0, η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card := by
    by_contra! hlt
    have hW0ne : W0.Nonempty := Finset.card_pos.mp hW0_pos
    have hsum_lt : ∑ r ∈ W0, ((B.filter (fun L => r ∈ L)).card : ℝ) <
        ∑ _r ∈ W0, η * (S.card : ℝ) := Finset.sum_lt_sum_of_nonempty hW0ne hlt
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have hW0_le : (W0.card : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.card_le_card _h0
    have hbound : (W0.card : ℝ) * (η * (S.card : ℝ)) ≤ η * (S.card : ℝ) ^ 2 := by
      nlinarith
    linarith
  obtain ⟨r₀, hr₀, hdeg⟩ := hex_r
  have hshadow := shadow_card_eq_star_card _hd01 (fun L hL => (hB L hL).1)
    (fun L hL => (hB L hL).2.1) hr₀
  have hBr_pos : 0 < (B.filter (fun L => r₀ ∈ L)).card := by
    have : (0 : ℝ) < ((B.filter (fun L => r₀ ∈ L)).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hdeg
    exact_mod_cast this
  obtain ⟨L₀, hL₀⟩ := Finset.card_pos.mp hBr_pos
  have hL₀B : L₀ ∈ B := (Finset.mem_filter.mp hL₀).1
  have hr₀L₀ : r₀ ∈ L₀ := (Finset.mem_filter.mp hL₀).2
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, -⟩ := (hB L₀ hL₀B).1
  set F : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C (b 1 - a 1) * MvPolynomial.X 0 - MvPolynomial.C (b 0 - a 0) * MvPolynomial.X 1
      + MvPolynomial.C (a 0 * b 1 - a 1 * b 0) with hFdef
  have hFne : F ≠ 0 := by
    intro h
    have h1 : b 1 - a 1 = 0 := by
      have := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) h
      simp [hFdef, MvPolynomial.coeff_C, MvPolynomial.coeff_X] at this
      exact this
    have h0 : b 0 - a 0 = 0 := by
      have := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) h
      simp [hFdef, MvPolynomial.coeff_C, MvPolynomial.coeff_X] at this
      exact this
    apply hab
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  have hFdeg : F.totalDegree ≤ 1 := by
    rw [hFdef]
    compute_degree_le
  have hFzero : ∀ p : ℝ², p ∈ (line[ℝ, a, b] : Set ℝ²) → eval (fun i => p i) F = 0 := by
    intro p hp
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
    obtain ⟨t, rfl⟩ := hp
    simp only [hFdef, map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨F, hFne, hFdeg, ?_⟩
  -- The points of `W0` on `L₀` are counted by the filter of `F`-zeros.
  have hsub : W0.filter (fun p => p ∈ L₀) ⊆ W0.filter (fun p => eval (fun i => p i) F = 0) := by
    intro p hp
    obtain ⟨hpW0, hpL⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpW0, hFzero p hpL⟩
  have hcard := Finset.card_le_card hsub
  rw [hone L₀ hL₀B] at hcard
  have hS_ge : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hN
  have hc : η / 2 * (S.card : ℝ) ≤ 1 := by
    nlinarith [hη, hS_ge]
  calc η / 2 * (S.card : ℝ) ≤ 1 := hc
    _ = ((W0.filter (fun p => p ∈ L₀)).card : ℝ) := by rw [hone L₀ hL₀B]; norm_num
    _ ≤ _ := by exact_mod_cast hcard

end Erdos101R1H1R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := Erdos101R1H1R2H2.h2
