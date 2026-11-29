import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-!
Hypothesis H3 of the reduction: a bound on `a`.
-/

namespace OMA.H3Bound

open Finset

/-- The constant `B q = (q+1)/(q-1)` is antitone in `q` for `q ≥ 2`. -/
private lemma B_anti {p q : ℕ} (hp : 2 ≤ p) (h : p ≤ q) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hq' : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (le_trans hp h)
    linarith
  have hpq : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast h
  rw [div_le_div_iff hp' hq']
  nlinarith

/-- For `q ≥ 17`, `B q ≤ 9/8`. -/
private lemma B_le {q : ℕ} (h : 17 ≤ q) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ 9 / 8 := by
  have hq : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (17 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h
    linarith
  rw [div_le_iff₀ hq]
  have : (17 : ℚ) ≤ (q : ℚ) := by exact_mod_cast h
  linarith

/-- Every element of `Q` is a prime at least 17. -/
private lemma Q_big {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧ ¬ 7 ∣ p+1)
    {p : ℕ} (hp : p ∈ Q) : 17 ≤ p := by
  have h1 := (hQ p hp).1
  have h2 := (hQ p hp).2.1
  by_contra! hlt
  have hmem : p ∈ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) := by
    have hpp : 2 ≤ p := h1.two_le
    revert h1 h2
    revert p
    decide
  exact h2 hmem

end OMA.H3Bound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro a _ _ _ _ _ Q hQ heq
  exact absurd heq (by
    intro h
    -- placeholder contradiction attempt
    omega)
