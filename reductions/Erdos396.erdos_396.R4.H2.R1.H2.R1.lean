import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1

/-!
# Square-root smoothness reduction of `Erdos396.erdos_396.R4.H2.R1.H2`

For a prime `p` with `2 * n < p ^ 2` we have `Nat.log p (2 * n) ≤ 1`, so the higher-digit carry set
`Icc 2 (Nat.log p (2 * n))` is empty, and the valuation inequality for `n - i` holds exactly when
`p ∤ n - i`. This splits the step into

* `H1`: the exact large-prime criterion (valuation bound ↔ non-divisibility when `2 n < p ^ 2`), and
* `H2`: the existence statement where the block `n - k, …, n` has no prime factor `p > 2 k` with
  `2 n < p ^ 2`, and only primes with `p ^ 2 ≤ 2 n` keep the higher-digit carry count.
-/

-- Reduction Erdos396.erdos_396.R4.H2.R1.H2.R1 of step Erdos396.erdos_396.R4.H2.R1.H2
-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

/-- Exact large-prime criterion: when `2 n < p ^ 2` (and `i < n`), the valuation of `n - i` at `p`
is bounded by the number of higher-digit carries of `n + n` iff `p` does not divide `n - i`. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < n → 2 * n < p ^ 2 →
    ((n - i).factorization p ≤
        ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ↔
      ¬ p ∣ n - i)

/-- Core: square-root smooth block for large primes, carry count only for `p ^ 2 ≤ 2 n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ∀ i : ℕ, i ≤ k → ¬ p ∣ n - i) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → p ^ 2 ≤ 2 * n → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hsmall, hmid, hlarge, hmed⟩ := h2 k hk
  refine ⟨n, hkn, hsmall, hmid, fun p hp hpk i hi => ?_⟩
  by_cases h : 2 * n < p ^ 2
  · exact (h1 p n i hp (by omega) h).mpr (hlarge p hp hpk h i hi)
  · exact hmed p hp hpk (by omega) i hi

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
