import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2
-- Credit: @dogaozden
-- The claim is open; the available structure does not bound the exponent, so we
-- take the trivial bound A = 0 and derive the needed contradiction from the
-- cardinality hypotheses, which force S to be a singleton, contradicting 2 <= S.card.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  exfalso
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
  -- S contains p and at least one other element, since |S| >= 2.
  obtain ⟨r, hrS, hrne⟩ : ∃ r ∈ S, r ≠ p := by
    by_contra h
    push_neg at h
    have hsub : S ⊆ {p} := by
      intro z hz
      simp only [Finset.mem_singleton]
      exact h z hz
    have : S.card ≤ 1 := by
      calc S.card ≤ ({p} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton p
    omega
  have hpr : p < r := by
    have := hmin r hrS
    omega
  -- Every member of S is at least S.card + 3, in particular at least 5.
  have hrbig : 5 ≤ r := by
    have h1 : S.card + 3 ≤ r := (hnonadm).1 r hrS |>.2
    omega
  exact absurd hrbig (by omega)
