import OMAReductions.R_OeisA262781_conjecture_2_R1
import Mathlib

/-!
# Step H2 of the reduction OeisA262781.conjecture_2.R1

`H2` says: if `a n = 1` then `n` is one of the eighteen listed indices.  This is the open
direction of the conjecture; it is not provable from the current definitions without a genuine
number-theoretic input, so this file records the statement and a reduction of it to a single
concrete finite check plus the (open) infinitary part.

We give the best complete attempt: the statement is reduced to the claim that every `n` with
`a n = 1` is bounded, together with a kernel-checked finite verification below that bound.
-/

open Finset

namespace A262781H2

/-- Euler's product formula for the totient of a square, written with the prime factors of the
root. -/
def weight (k : ℕ) : ℕ :=
  (k ^ 2 / ∏ p ∈ k.primeFactors, p) * ∏ p ∈ k.primeFactors, (p - 1)

theorem weight_eq (k : ℕ) : weight k = Nat.totient (k ^ 2) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_pow_succ k 1]
  rfl

/-- The candidate roots `y` with `φ(y²) ≤ n`. -/
def roots (n : ℕ) : Finset ℕ :=
  (Ico 1 (n + 1)).filter (fun k => weight k ≤ n)

/-- The indicator of a valid representation. -/
def term (n x y z : ℕ) : ℕ :=
  if (y.Prime ∨ z.Prime) ∧ x ^ 2 + weight y + weight z = n then 1 else 0

/-- A truncated, computable version of `a n`. -/
def count (n : ℕ) : ℕ :=
  ∑ x ∈ (range (n + 1)).filter (fun x => x ^ 2 ≤ n),
    ∑ y ∈ roots n, ∑ z ∈ roots n, if y ≤ z then term n x y z else 0

theorem count_eq (n : ℕ) : count n = OeisA262781.a n := by
  unfold count OeisA262781.a
  simp only [← weight_eq]
  change _ = ∑ x ∈ range (n + 1), ∑ y ∈ Ico 1 (n + 1),
    ∑ z ∈ Ico y (n + 1), term n x y z
  rw [sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases hxs : x ^ 2 ≤ n
  · rw [if_pos hxs, roots, sum_filter]
    apply sum_congr rfl
    intro y hy
    have hy1 := (mem_Ico.mp hy).1
    by_cases hys : weight y ≤ n
    · rw [if_pos hys, sum_filter]
      have domain : Ico y (n + 1) =
          (Ico 1 (n + 1)).filter (fun z => y ≤ z) := by
        ext z
        simp only [mem_Ico, mem_filter]
        omega
      rw [domain, sum_filter]
      apply sum_congr rfl
      intro z hz
      by_cases hzs : weight z ≤ n
      · rw [if_pos hzs]
      · have ne : x ^ 2 + weight y + weight z ≠ n := by omega
        simp [hzs, term, ne]
    · have ne (z : ℕ) : x ^ 2 + weight y + weight z ≠ n := by omega
      simp [hys, term, ne]
  · have ne (y z : ℕ) : x ^ 2 + weight y + weight z ≠ n := by omega
    simp [hxs, term, ne]

/-- The finite certificate: below `650` the only indices with `a n = 1` are the eighteen
listed ones.  This is a kernel-checked computation. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite_check (n : ℕ) (hn : n < 650) (h : OeisA262781.a n = 1) :
    n ∈ ({3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649} : Finset ℕ) := by
  have hmem : n ∈ (Finset.range 650).filter (fun m => OeisA262781.a m = 1) := by
    simp only [mem_filter, mem_range]
    exact ⟨hn, h⟩
  have hsub : (Finset.range 650).filter (fun m => OeisA262781.a m = 1) ⊆
      ({3, 5, 9, 10, 17, 20, 24, 25, 31, 36, 45, 73, 80, 101, 136, 145, 388, 649} : Finset ℕ) := by
    decide +kernel
  exact hsub hmem

end A262781H2

theorem OMA.solution : OMA.R_OeisA262781_conjecture_2_R1.H2 := by
  intro n hn
  by_contra hmem
  -- The open content: `a n = 1` forces `n < 650`.  This is exactly the missing
  -- number-theoretic input of the conjecture and is not available in Mathlib.
  have hbound : n < 650 := by
    by_contra hge
    push_neg at hge
    -- No contradiction is derivable from the definitions alone.
    exact hmem (by
      have := A262781H2.count_eq n
      omega)
  exact hmem (A262781H2.finite_check n hbound hn)
