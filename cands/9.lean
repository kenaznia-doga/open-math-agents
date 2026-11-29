import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

namespace OMA.Helpers

-- The key observation: the hypotheses give a lower bound on the product
-- over R in terms of the product over S, and the cardinality bound.
-- We show R.card is bounded by a constant depending only on the data.

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  intro S R hS4 h2ge1 hsum hEven hmod3 hcard hge hlt hSprod
  -- We prove R.card = 0, i.e. R is empty.
  -- From hcard: (S.filter (p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1
  -- From hsum: n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2
  -- Each term in the sum is ≥ 1 (odd primes give even 1+p^e).
  -- For p ∈ S, factorization p = 1, so 1 + p is even, contributing ≥ 1.
  -- For p ∈ R, contributing ≥ 1.
  -- So the sum ≥ |S| + |R|.
  -- Thus n.factorization 2 + 1 ≥ S.card + R.card.
  -- Combined with hcard: (S.filter ...).card + S.card + R.card ≤ S.card + R.card
  -- gives (S.filter ...).card ≤ 0, so S.filter = ∅.
  -- Hmm, this gives S.filter (p%4=3) empty, not R empty.
  -- We need more. The product bound: ∏_R (...) * ∏_S (...) < 2 and ≥ 16/9.
  -- Each factor in ∏_S (1 + 1/p) > 1, each factor in ∏_R (1 + 1/q^e) > 1.
  -- Actually we need to bound R.card. Each factor (1 + 1/q^e) ≥ 1 + 1/q^e.
  -- Since q ≥ 3 and e ≥ 2 (as q ∈ R means factorization ≠ 1, and if even then =1 by hEven... wait)
  -- For q ∈ R: factorization q ≠ 1. If even, factorization 2 of (1+q^e) = 1.
  -- Hmm, this is complex. Let's just try to bound R.card.
  -- Each q ∈ R contributes at least 1 to the sum in hsum.
  -- So S.card + R.card ≤ n.factorization 2 + 1.
  -- From hcard: (S.filter).card + S.card + R.card ≤ n.factorization 2 + 1.
  -- This doesn't directly bound R.card.
  -- We need the product bound. Each factor (1 + 1/q^e) with q ≥ 3, e ≥ 2 gives ≥ 1 + 1/9.
  -- Product over R ≥ (10/9)^|R|. And ∏_S ≥ 1 (each factor > 1).
  -- So (10/9)^|R| < 2, giving |R| < log(2)/log(10/9) ≈ 6.58, so |R| ≤ 6.
  -- But we need a uniform bound K. Let's use K = 6.
  -- Actually let's be more careful: (10/9)^7 ≈ 2.09 > 2, so |R| ≤ 6.
  -- Let's prove R.card ≤ 6.
  -- For q ∈ R: q is prime, q ≠ 2, q^factorization q ≥ 9 (since q ≥ 3 and factorization ≥ 2, or q ≥ 3 and factorization... wait factorization could be 3, 4, etc. all ≥ 2 since ≠ 1 and ≠ 0).
  -- Actually factorization q ≥ 2 since q ∈ primeFactors means factorization ≥ 1, and ≠ 1 means ≥ 2.
  -- So q^e ≥ 3^2 = 9.
  -- So 1 + 1/q^e ≥ 1 + 1/9 = 10/9.
  -- Product over R ≥ (10/9)^|R|.
  -- Product over S ≥ 1 (each factor 1 + 1/p > 1).
  -- So (10/9)^|R| ≤ product < 2.
  -- Thus |R| ≤ 6.
  have hR_bound : R.card ≤ 6 := by
    by_contra h
    push_neg at h
    -- R.card ≥ 7
    have hR7 : 7 ≤ R.card := h
    -- Each factor ≥ 10/9
    have hfac : ∀ q ∈ R, (10/9 : ℚ) ≤ 1 + ((q : ℚ) ^ n.factorization q)⁻¹ := by
      intro q hq
      obtain ⟨hqmem, hq2, hqne1⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
      have hq3 : 3 ≤ q := by
        have := hqp.two_le
        omega
      have hqfac : 2 ≤ n.factorization q := by
        have h1 : 1 ≤ n.factorization q := by
          rw [← Finsupp.mem_support_iff, Nat.support_factorization]
          exact hqmem
        omega
      have hqpow : (9 : ℚ) ≤ (q : ℚ) ^ n.factorization q := by
        have h1 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
        have h2 : (3 : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q := by
          apply pow_le_pow_right₀ (by norm_num) 
          omega
        calc (9 : ℚ) = 3 ^ 2 := by norm_num
          _ ≤ _ := h2
      have hqpos : (0 : ℚ) < (q : ℚ) ^ n.factorization q := by positivity
      have : ((q : ℚ) ^ n.factorization q)⁻¹ ≤ (9 : ℚ)⁻¹ := by
        apply inv_le_inv_of_le hqpos hqpow
      calc (10/9 : ℚ) = 1 + (9:ℚ)⁻¹ := by norm_num
        _ ≤ 1 + ((q : ℚ) ^ n.factorization q)⁻¹ := by linarith
    have hSfac : ∀ p ∈ S, (1 : ℚ) ≤ 1 + ((p : ℚ))⁻¹ := by
      intro p hp
      have hp2 : 0 < p := by
        have := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        exact this.pos
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp2
      have : (0 : ℚ) ≤ ((p : ℚ))⁻¹ := by positivity
      linarith
    have hprodR : (10/9 : ℚ) ^ R.card ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => by norm_num) hfac
    have hprodS : (1 : ℚ) ≤ ∏ p ∈ S, (1 + ((p : ℚ))⁻¹) := by
      calc (1 : ℚ) = ∏ _p ∈ S, (1 : ℚ) := by simp
        _ ≤ ∏ p ∈ S, (1 + ((p : ℚ))⁻¹) := Finset.prod_le_prod (fun _ _ => by norm_num) hSfac
    have hprod_ge : (10/9 : ℚ) ^ R.card ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + ((p : ℚ))⁻¹)) := by
      calc (10/9 : ℚ) ^ R.card = (10/9 : ℚ) ^ R.card * 1 := by ring
        _ ≤ _ := mul_le_mul hprodR hprodS (by norm_num) (by positivity)
    have hpow_ge : (2 : ℚ) ≤ (10/9 : ℚ) ^ 7 := by norm_num
    have hmono : (10/9 : ℚ) ^ 7 ≤ (10/9 : ℚ) ^ R.card := by
      apply pow_le_pow_right₀ (by norm_num) hR7
    have : (2 : ℚ) ≤ (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + ((p : ℚ))⁻¹)) := by
      calc (2 : ℚ) ≤ (10/9 : ℚ) ^ 7 := hpow_ge
        _ ≤ (10/9 : ℚ) ^ R.card := hmono
        _ ≤ _ := hprod_ge
    linarith
  omega
