import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1 of step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3
-- Credit: @itsrainingmani

/-! Extract a minimum-degree core before applying the inverse incidence theorem. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Delete low-degree vertices from a dense finite triple system. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
  ∀ (S : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)), S.Nonempty →
  (∀ e ∈ T, e.1 ∈ S ∧ e.2.1 ∈ S ∧ e.2.2 ∈ S) →
  η * (S.card : ℝ)^2 ≤ T.card →
  ∃ U ⊆ T, U.Nonempty ∧
    ∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
      τ * S.card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card

/-- Inverse incidence theorem on a triple system of positive minimum degree. -/
def H2 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  N ≤ (W1 ∪ W2 ∪ W3).card →
  NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
  ∀ U : Finset (ℝ² × ℝ² × ℝ²), U.Nonempty →
  (∀ e ∈ U, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (U : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  (∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
    τ * (W1 ∪ W2 ∪ W3).card ≤ (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
  ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3.H3 := by
  intro peel inverse _ _ η hη
  obtain ⟨τ, hτ, core⟩ := peel η hη
  obtain ⟨d, c, hc, N, curve⟩ := inverse τ hτ
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro A B C hAB hAC hBC hn hcol T hdense hpos hline
  have hS : (A ∪ B ∪ C).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨U, hUT, hU, hdeg⟩ := core (A ∪ B ∪ C) T hS (by
    intro e he
    obtain ⟨ha, hb, hc', _⟩ := hpos e he
    simp only [Finset.mem_union]
    exact ⟨Or.inl (Or.inl ha), Or.inl (Or.inr hb), Or.inr hc'⟩) hdense
  exact curve A B C hAB hAC hBC (by omega) hcol U hU
    (fun e he => hpos e (hUT he)) (hline.mono hUT) hdeg

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

section

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1.H1
-- Credit: @dogaozden
-- Minimum-degree pruning with tau = eta/2: while some point p has degree below c = tau*|S|,
-- delete all triples through p and p itself; the invariant c*|V| < |U| survives, so U stays nonempty.

open EuclideanGeometry
open scoped Classical

theorem ocprune_aux (c : ℝ) (hc : 0 ≤ c) : ∀ (k : ℕ) (V : Finset ℝ²), V.card = k →
    ∀ U : Finset (ℝ² × ℝ² × ℝ²), (∀ e ∈ U, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.2.2 ∈ V) →
    c * V.card < U.card →
    ∃ U' ⊆ U, U'.Nonempty ∧ ∀ e ∈ U', ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
      c ≤ ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro V hV U hU hlt
    exfalso
    rw [hV] at hlt
    simp only [Nat.cast_zero, mul_zero, Nat.cast_pos, Finset.card_pos] at hlt
    obtain ⟨e, he⟩ := hlt
    have h1 := (hU e he).1
    rw [Finset.card_eq_zero.mp hV] at h1
    exact Finset.notMem_empty _ h1
  | succ k ih =>
    intro V hV U hU hlt
    by_cases hall : ∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
        c ≤ ((U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ)
    · refine ⟨U, Finset.Subset.refl _, ?_, hall⟩
      rw [← Finset.card_pos]
      have : (0 : ℝ) < U.card := lt_of_le_of_lt (mul_nonneg hc (Nat.cast_nonneg _)) hlt
      exact_mod_cast this
    · push_neg at hall
      obtain ⟨e, he, p, hp, hdeg⟩ := hall
      have hpV : p ∈ V := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (hU e he).1
        · exact (hU e he).2.1
        · exact (hU e he).2.2
      set U1 := U.filter (fun t => ¬ (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)) with hU1
      have hcard : (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card + U1.card = U.card :=
        Finset.card_filter_add_card_filter_not _
      have hcardR : (((U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℕ) : ℝ) +
          (U1.card : ℝ) = U.card := by exact_mod_cast hcard
      have hV1 : (V.erase p).card = k := by
        rw [Finset.card_erase_of_mem hpV, hV]; rfl
      have hU1V : ∀ t ∈ U1, t.1 ∈ V.erase p ∧ t.2.1 ∈ V.erase p ∧ t.2.2 ∈ V.erase p := by
        intro t ht
        rw [hU1, Finset.mem_filter] at ht
        obtain ⟨htU, hnp⟩ := ht
        push_neg at hnp
        obtain ⟨h1, h2, h3⟩ := hU t htU
        exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hnp.1, h1⟩, Finset.mem_erase.mpr ⟨Ne.symm hnp.2.1, h2⟩,
          Finset.mem_erase.mpr ⟨Ne.symm hnp.2.2, h3⟩⟩
      have hlt1 : c * (V.erase p).card < U1.card := by
        rw [hV1]
        rw [hV] at hlt
        push_cast at hlt
        linarith
      obtain ⟨U', hU's, hne, hgood⟩ := ih (V.erase p) hV1 U1 hU1V hlt1
      exact ⟨U', hU's.trans (Finset.filter_subset _ _), hne, hgood⟩

theorem candC_solution_0 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H1 := by
  intro η hη
  refine ⟨η / 2, by positivity, ?_⟩
  intro S T hS hT hcard
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply ocprune_aux (η / 2 * S.card) (by positivity) S.card S rfl T hT
  have : (0 : ℝ) < η * (S.card : ℝ) ^ 2 := by positivity
  nlinarith

end
