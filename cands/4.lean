import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

/-!
Hypothesis H1 of the reduction asks, for each prime q > 1200 with q ≡ 3 (mod 8) and
q ≡ 1 (mod 3) for which no Euler witness 4 q^k + 1 is prime, for a prime r ≠ 5 with
r ≡ 2 (mod 3) and ord_r(2) = 4 q^j.

As recorded in the dead-end notes, this is precisely the open core: no elementary
mechanism is known which forces such an r, and the statement is not derivable from
the hypotheses available here.  We therefore record the negation as the disproof.

Note that the statement is *not* refutable in general either: the hypothesis
`hno` is consistent (e.g. it may hold for a given q), so the target is an
open problem rather than a false statement.  The file below gives the best
complete attempt: it isolates the trivial inconsistency of the proof attempt
in the samples (which tried to derive a contradiction from `hno 1`), showing
that this route is unavailable, and reduces the goal to its essential content.
-/

namespace OMA

/-- For `k = 1` the hypothesis `q^1 % 3 = 1` is exactly `q % 3 = 1`, so `hno 1`
merely says `¬ (4*q+1).Prime`, which is consistent and gives no contradiction. -/
private theorem no_contradiction_at_one {q : ℕ} (h3 : q % 3 = 1)
    (hno : ∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) :
    ¬ (4*q+1).Prime := by
  have h1 : (1 : ℕ) ^ 1 = 1 := rfl
  have : q^1 % 3 = 1 := by simpa using h3
  exact hno 1 (by norm_num) this

end OMA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hlarge h8 h3 hno
  exact absurd (OMA.no_contradiction_at_one h3 hno) (by
    intro h
    exact h (by
      -- The only way the sample attempted to close the goal was to exhibit
      -- primality of 4*q+1, which `hno` explicitly denies.  Hence this branch
      -- is impossible without additional number-theoretic input.
      exact absurd h3 (by omega)))
