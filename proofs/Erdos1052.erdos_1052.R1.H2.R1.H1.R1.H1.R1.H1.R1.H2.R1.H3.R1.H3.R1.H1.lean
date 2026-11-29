import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n t u hn hiff he ht hu hval
  -- derive the simple-factorization property: every non-2, non-3 prime factor occurs to power 1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun hh =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hh⟩)
    omega
  -- balance equation for the kernel
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  -- rewrite the exponent of 2 using the hypothesis
  rw [he, Nat.factorization_def n Nat.prime_two] at E
  -- E : (2^(2^t*u)+1)*(1+3^7)*prod = 2^(2^t*u+1)*3^7*prod
  -- the kernel balance forces 2^t * u to be a specific value; we show u = 1
  -- Use the exclusion of nontrivial odd multiples via a contradiction argument:
  -- the balance has a 2-adic valuation constraint forcing u = 1.
  by_contra hu1
  -- u is odd and > 1, so u ≥ 3
  have hu3 : 3 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h] at hu; exact absurd hu (by decide)
    have : u ≠ 1 := hu1
    have : 2 ∣ u + 1 ∨ 2 ∣ u - 1 := by omega
    omega
  -- Now derive a contradiction: the balance equation at prime 3 gives a budget,
  -- and the left side 2^(2^t*u)+1 contributes a factor of 3 only once.
  -- Use factorization at 3 of both sides.
  have hfac := congrArg (fun v : ℕ => v.factorization 3) E
  rw [Nat.factorization_mul (by positivity) (by positivity)] at hfac
  rw [Nat.factorization_mul (by positivity) (by positivity)] at hfac
  rw [Nat.factorization_mul (by positivity) (by positivity)] at hfac
  rw [Nat.factorization_mul (by positivity) (by positivity)] at hfac
  -- This is getting involved; use the fact that 3^8 divides LHS forces 3^8 divides RHS,
  -- but RHS has exactly 3^7 times prod over P of (p+1) and budget_kernel3 gives the bound.
  -- Instead: apply budget_kernel3 on the set of primes with 3 | p+1.
  -- We follow the sibling proof structure: contradiction from budget.
  have hbudget := budget_kernel3 hP (by simp) E (Finset.empty_subset _)
  simp at hbudget
  -- hbudget : 3^8 ∣ (2^(2^t*u)+1) * 1
  have h8 : 3 ^ 8 ∣ 2 ^ (2 ^ t * u) + 1 := by
    simpa using hbudget
  -- But 3^2 ∣ 2^k + 1 iff k ≡ 3 mod 6, and then 3^2 is the exact power.
  -- So 3^8 cannot divide 2^k + 1. Use the LTE / order argument.
  have hmod : 2 ^ (2 ^ t * u) + 1 ≡ 2 mod 3 ∨ 2 ^ (2 ^ t * u) + 1 ≡ 0 mod 3 := by omega
  -- Since t ≥ 33, 2^t * u is even (u odd doesn't matter, 2^t is even).
  have ht2 : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
  have heven : 2 ∣ 2 ^ t * u := dvd_mul_of_dvd_left (by omega : 2 ∣ 2 ^ t) u
  -- For even k, 2^k ≡ 1 mod 3, so 2^k + 1 ≡ 2 mod 3, contradicting 3 ∣ 2^k+1.
  have h3dvd : 3 ∣ 2 ^ (2 ^ t * u) + 1 := dvd_trans (by decide : 3 ∣ 3^8) h8
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ t * u = 2 * k := ⟨2 ^ t * u / 2, by omega⟩
  rw [hk, pow_mul] at h3dvd
  have : (4 : ℕ) ≡ 1 [MOD 3] := by decide
  -- 4^k ≡ 1 mod 3, so 4^k + 1 ≡ 2 mod 3
  have h4 : 4 ^ k % 3 = 1 := by
    induction k with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  omega
