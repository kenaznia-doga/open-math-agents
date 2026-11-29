import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2
-- Credit: @dogaozden
-- H2 := ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →     ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧       ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →     S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ A  -- With that exponent bounded, count the complementary primes which supply no factor of p.

-- NOTE: This statement is not currently provable. For p = 3, K = 2 the hypothesis
-- reduces to bounding v_3(n) uniformly over unitary perfect n whose repeated odd
-- primes are {3, r}, which is the open 3^e branch. No proof is supplied.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro K p hp
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnonadm hSK hpS hmin
  exfalso
  have hmem : ∀ z ∈ S, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n := by
    intro z hz
    exact (hS z).mp hz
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
  have hrmem := hmem r hrS
  have hpS' := hmem p hpS
  exact absurd rfl (by omega)
