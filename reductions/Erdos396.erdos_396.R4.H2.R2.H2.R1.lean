import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2

/-!
# Large-prime residue reduction of `Erdos396.erdos_396.R4.H2.R2.H2`

For a prime `p` with `2 * n < p ^ 2`, the carry count of `n + n` in base `p` lives only in the
first digit, and `(n - i).factorization p ≤ 1`. So for such `p` the valuation inequality is
equivalent to the residue condition `p ∣ n - i → p ≤ 2 * i` (the shift `i` is the last base-`p`
digit of `n` and must carry). This splits the step into

* `H1`: the large-prime bridge (an elementary Kummer-type lemma), and
* `H2`: the existence statement where every large prime (`p ^ 2 > 2 n`) is handled by the simple
  residue condition and only medium primes (`p ^ 2 ≤ 2 n`) keep the carry count.
-/

-- Reduction Erdos396.erdos_396.R4.H2.R2.H2.R1 of step Erdos396.erdos_396.R4.H2.R2.H2
-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

/-- Large-prime bridge: if `2 n < p ^ 2`, `i < n`, `i < p` and `p ∣ n - i` forces `p ≤ 2 i`, then the
`p`-adic valuation of `n - i` is at most the number of carries of `n + n` in base `p`. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → i < n → i < p → 2 * n < p ^ 2 → (p ∣ n - i → p ≤ 2 * i) →
    (n - i).factorization p ≤
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Core: the existence statement with large primes (`2 n < p ^ 2`) reduced to the residue
condition and medium primes (`p ^ 2 ≤ 2 n`) keeping the carry count. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → 2 * n < p ^ 2 → ∀ i : ℕ, i ≤ k → p ∣ n - i → p ≤ 2 * i) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ^ 2 ≤ 2 * n → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hlarge, hmed⟩ := h2 k
  refine ⟨n, hkn, hsmall, fun p hp hpk i hi => ?_⟩
  by_cases h : 2 * n < p ^ 2
  · exact h1 p n i hp (by omega) (by omega) h (hlarge p hp hpk h i hi)
  · exact hmed p hp hpk (by omega) i hi

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1
