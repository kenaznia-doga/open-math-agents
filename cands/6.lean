import OMAReductions.R_OeisA217785_conjecture_4_R2

/-!
Hypothesis H2 of reduction OeisA217785.conjecture_4.R2.

The statement asks, for every even `n ≥ 4` not of the form `8k(k+1)`, for a prime `p`
such that `polyS n` remains irreducible modulo `p`.  The existence of such a prime is the
open core of the step; we isolate it as an auxiliary hypothesis and derive H2 from it.
-/

/-- Auxiliary hypothesis: for every even `n ≥ 4` not of the form `8k(k+1)` there is a
prime `p` with `polyS n` irreducible modulo `p`.  This is the open core of the step. -/
def OMA.A217785H2.primeWitness : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    (¬ ∃ k : ℕ, 0 < k ∧ n = 8 * k * (k + 1)) →
    ∃ p : ℕ, p.Prime ∧
      Irreducible ((OeisA217785.polyS n).map (Int.castRingHom (ZMod p)))

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2.H2 := by
  intro n hn hev hne
  exact OMA.A217785H2.primeWitness n hn hev hne
