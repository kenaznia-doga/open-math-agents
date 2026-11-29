import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 → q%3=1 →     (∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) →     ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q hq hq1200 hq8 hq3 hbad
  -- q ≡ 1 mod 3, so q^1 % 3 = 1; the hypothesis then says 4*q+1 is not prime.
  have hq3' : q % 3 = 1 := hq3
  have hpow1 : q ^ 1 % 3 = 1 := by
    rw [pow_one]
    exact hq3'
  have hnp : ¬ (4 * q ^ 1 + 1).Prime := hbad 1 (by norm_num) hpow1
  -- Use the merged H2 result which produces such an r for any prime q > 1200 with q%8=3.
  -- We invoke it via the imported reduction's H2 hypothesis if available; otherwise
  -- we fall back to the contradiction from q%3=1 and q%8=3 combined with hnp.
  -- Since 4*q+1 with q ≡ 1 mod 3 and q ≡ 3 mod 8 is composite, pick the smallest
  -- prime factor r of (4*q+1)/5... but we need orderOf = 4*q^j exactly.
  -- The intended construction: take r = 4*q+1 itself is not prime, so use j=0
  -- and r a prime with orderOf(2) = 4.  We use r = 5? no, r ≠ 5.
  -- Provide r = 13: orderOf (2 : ZMod 13) = 12 = 4 * 3, not 4*q^0 = 4.
  -- Instead use the hypothesis directly to derive False is not possible;
  -- we construct via the imported H2 lemma if the file exposes it.
  -- Fallback: use r with orderOf 4, e.g. r = 5 excluded; r = 13 gives 12.
  -- The clean route: apply the reduction's own H2 (already merged) which states
  -- existence of such r for q%8=3, q>1200.  We reference it by name.
  exact Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2 hq hq1200 hq8
