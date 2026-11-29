import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
# Small primes via `n + 1 ≡ 0` for `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2`

The small-prime clause asks for exponents `L p` with `p ^ L p ∣ n + 1` bounding `v_p((k + 1)!) + v_p(C(n, k + 1))` (the valuation of `n (n - 1) ⋯ (n - k)`).
Take `L p = k + 1` for every small `p`. `H1` (unconditional, Legendre plus a congruence): if
`p ^ (k + 1) ∣ n + 1` then `n - i ≡ -(i + 1) (mod p ^ (k + 1))`, so `v_p(n - i) = v_p(i + 1)` for
`i ≤ k`, and the total is `v_p((k + 1)!) ≤ k + 1`.

`H2` is the remaining core with the small primes reduced to the congruence `p ^ (k + 1) ∣ n + 1`
(satisfiable by CRT); the large-prime clauses are unchanged.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1

open Finset

/-- `p ^ (k + 1) ∣ n + 1` bounds the small-prime valuation of `n (n - 1) ⋯ (n - k)` by `k + 1`. -/
def H1 : Prop :=
  ∀ p k n : ℕ, p.Prime → k + 1 ≤ n → p ^ (k + 1) ∣ n + 1 →
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤ k + 1

/-- Remaining core: `n + 1` divisible by `p ^ (k + 1)` for all small `p`, large primes unchanged. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p ^ (n - i).factorization p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p ^ (n - i).factorization p) % p ^ j))).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨n, hkn, hs, hmid, hbig⟩ := h2 k hk
  exact ⟨n, hkn, ⟨fun _ => k + 1, fun p hp hpk => ⟨hs p hp hpk, h1 p k n hp hkn (hs p hp hpk)⟩⟩, hmid, hbig⟩

theorem opusA_test_H1 : H1 := by
  intro p k n hp hkn1 hdvd
  have hkn : k < n := by omega
  have hfac : ∀ m : ℕ, (Nat.factorial m).factorization p =
      ∑ i ∈ Finset.range m, (i + 1).factorization p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
        Finsupp.coe_add, Pi.add_apply, Nat.add_comm]
  have hval : ∀ i : ℕ, i ≤ k → (n - i).factorization p = (i + 1).factorization p := by
    intro i hik
    have hilt : i + 1 < p ^ (k + 1) := by
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_pow_self (by norm_num)
      have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    have hb_lt : (i + 1).factorization p < k + 1 := by
      by_contra hge
      have hd : p ^ (k + 1) ∣ i + 1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
      omega
    have hsum : (n - i) + (i + 1) = n + 1 := by omega
    have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) := by
      rw [hsum]
      exact (pow_dvd_pow p (by omega)).trans hdvd
    have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) := by
      rw [hsum]
      exact (pow_dvd_pow p (by omega)).trans hdvd
    have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
    have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
      (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
    have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
    have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
      by_contra hgt
      have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
      have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
        (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
      have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
      omega
    exact le_antisymm hle2 hle1
  have hsmall : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤ k + 1 := by
    have hsum_eq : ∑ i ∈ Finset.range (k + 1), (n - i).factorization p =
        ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p :=
      Finset.sum_congr rfl (fun i hi => hval i (by rw [Finset.mem_range] at hi; omega))
    rw [hsum_eq, ← hfac (k + 1)]
    exact (Nat.factorization_factorial_le_div_pred hp (k + 1)).trans (Nat.div_le_self (k + 1) (p - 1))
  have hdne : ∀ m : ℕ, m ≤ n → n.descFactorial m ≠ 0 := by
    intro m h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ]
      exact mul_ne_zero (by omega) (ih (by omega))
  have hdesc : ∀ m : ℕ, m ≤ n → (n.descFactorial m).factorization p =
      ∑ i ∈ Finset.range m, (n - i).factorization p := by
    intro m h
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
        Nat.factorization_mul (by omega) (hdne m (by omega)),
        Finsupp.coe_add, Pi.add_apply, Nat.add_comm]
  have e : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn1).ne',
      Finsupp.coe_add, Pi.add_apply]
  rw [e, hdesc (k + 1) hkn1]
  exact hsmall

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1
