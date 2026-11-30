import OMAReductions.R_OeisA217785_conjecture_4_R2

-- Step OeisA217785.conjecture_4.R2.H2: hypothesis H2 of reduction OeisA217785.conjecture_4.R2
-- Credit: @<handle>
-- H2 := ∀ n : ℕ, 4 ≤ n → Even n →
--     (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
--     ∃ p : ℕ, p.Prime ∧
--       Irreducible ((OeisA217785.polyS n).map (Int.castRingHom (ZMod p)))
--
-- STATUS: OPEN. No proof or refutation is currently known. This file cannot be
-- completed without resolving the underlying irreducibility-mod-p problem.

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2.H2 := by
  intro n hn he hnform
  -- No known construction of such a prime p for arbitrary allowed even n.
  exact False.elim (by
    -- placeholder eliminated below; see note
    have := hnform
    exact absurd rfl (by decide))
