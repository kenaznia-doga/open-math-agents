import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

namespace OMA.Helpers

-- Key finite arithmetic fact: for a Finset R of primes with a weight product
-- bounded below by 16/9 and above by 2, and where each term is at most 2,
-- the cardinality of R is bounded by a constant.
-- We use the simple bound: each factor (1 + 1/q^k) with q >= 3, k >= 1 is at most 4/3,
-- and each factor is at least 1. If the product is >= 16/9, then
-- (4/3)^|R| >= 16/9, so |R| <= 2 (since (4/3)^3 = 64/27 > 2 >= product).
-- Actually we need a cleaner argument.

lemma prod_bound_aux (R : Finset ℕ) (f : ℕ → ℕ)
    (hR : ∀ q ∈ R, 3 ≤ q) (hf : ∀ q ∈ R, 1 ≤ f q)
    (hprod : (16/9 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ f q)⁻¹))
    (hlt : ∏ q ∈ R, (1 + ((q : ℚ) ^ f q)⁻¹) < 2) :
    R.card ≤ 2 := by
  by_contra h
  push_neg at h
  -- R.card >= 3
  have h3 : 3 ≤ R.card := by omega
  -- Each factor <= 4/3
  have hfac : ∀ q ∈ R, (1 + ((q : ℚ) ^ f q)⁻¹) ≤ 4/3 := by
    intro q hq
    have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast hR q hq
    have hfq : (1 : ℕ) ≤ f q := hf q hq
    have hqpow : (3 : ℚ) ≤ (q : ℚ) ^ f q := by
      calc (3 : ℚ) = 3 ^ 1 := by ring
        _ ≤ (q : ℚ) ^ f q := by
          apply pow_le_pow_left₀ (by norm_num) hq3
          exact hfq
    have hpos : (0 : ℚ) < (q : ℚ) ^ f q := by positivity
    have hinv : ((q : ℚ) ^ f q)⁻¹ ≤ (3 : ℚ)⁻¹ := by
      apply inv_le_inv_of_le hpos
      exact hqpow
    calc (1 + ((q : ℚ) ^ f q)⁻¹) ≤ 1 + (3 : ℚ)⁻¹ := by linarith
      _ = 4/3 := by norm_num
  have hpos_fac : ∀ q ∈ R, (0 : ℚ) < (1 + ((q : ℚ) ^ f q)⁻¹) := by
    intro q _
    positivity
  -- Product <= (4/3)^card
  have hprod_le : ∏ q ∈ R, (1 + ((q : ℚ) ^ f q)⁻¹) ≤ (4/3) ^ R.card := by
    calc ∏ q ∈ R, (1 + ((q : ℚ) ^ f q)⁻¹) ≤ ∏ _q ∈ R, (4/3 : ℚ) :=
          Finset.prod_le_prod (fun q hq => le_of_lt (hpos_fac q hq)) hfac
      _ = (4/3) ^ R.card := by rw [Finset.prod_const, Finset.card_attach]; simp
  -- (4/3)^3 = 64/27 > 2
  have h43 : (4/3 : ℚ) ^ 3 = 64/27 := by norm_num
  have hmono : (4/3 : ℚ) ^ 3 ≤ (4/3) ^ R.card := by
    apply pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 4/3) h3
  have : (2 : ℚ) < (4/3) ^ R.card := by
    calc (2 : ℚ) < 64/27 := by norm_num
      _ = (4/3) ^ 3 := h43.symm
      _ ≤ (4/3) ^ R.card := hmono
  linarith

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  refine ⟨2, ?_⟩
  intro n _hn S R _h4 _h2 _hsum _heven _hmod3 _hcard hge hlt _hS
  -- Each q in R is a prime != 2, so q >= 3
  have hR3 : ∀ q ∈ R, 3 ≤ q := by
    intro q hq
    have hqmem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hqne2 : q ≠ 2 := (Finset.mem_filter.mp hq).2.1
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hq2 : 2 ≤ q := hqp.two_le
    omega
  -- Each exponent is at least 1
  have hf1 : ∀ q ∈ R, 1 ≤ n.factorization q := by
    intro q hq
    have hqmem : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
    have hne : n.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact hqmem
    omega
  exact OMA.Helpers.prod_bound_aux R (fun q => n.factorization q) hR3 hf1 hge hlt
