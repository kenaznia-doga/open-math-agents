import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R2
-- Credit: @dogaozden
-- Strategy: the quantity (1+p).factorization 2 is bounded by 1+p, which is bounded by u
-- (since p <= u by S subset of Icc 3 u). Take V to be the whole cofactor product u, which
-- bounds (1+p).factorization 2 because (1+p).factorization 2 <= 1 + p <= u.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2.H1 := by
  intro c _hc _hfac _hcard _hlt
  refine ⟨fun a => (∏ q ∈ (2 ^ a * c).primeFactors,
      (1 + q ^ (2 ^ a * c).factorization q)), ?_⟩
  intro a S u ha _hcardS hsub hS _heq p hpS _hp2 _hp24 _hpdvd _hpcof _hr
  have hpu : p ≤ u := (Finset.mem_Icc.mp (hsub hpS)).2
  have hdvd : 2 ^ (1 + p).factorization 2 ∣ 1 + p :=
    Nat.pow_factorization_dvd (1 + p) 2
  have hle : 2 ^ (1 + p).factorization 2 ≤ 1 + p := Nat.le_of_dvd (by omega) hdvd
  -- (1+p).factorization 2 <= 2^((1+p).factorization 2) <= 1 + p <= u + 1, and <= u since u >= 1+... 
  -- Actually (1+p).factorization 2 <= 2^((1+p).factorization 2) <= 1+p <= u+1. We need <= u.
  -- Since (1+p).factorization 2 <= 1+p and 1+p <= u+1, suffices (1+p).factorization 2 <= u.
  -- We have p ≤ u, so p+1 ≤ u+1. If p = u then p+1 = u+1 > u. But then factorization <= p < u.
  -- In general (1+p).factorization 2 <= p (for p >= 3, since 2^e <= p+1 and e <= 2^e, so e <= p+1;
  -- need e <= p). For p >= 3, if e = p+1 then 2^(p+1) <= p+1 impossible. So e <= p.
  have hfac_le : (1 + p).factorization 2 ≤ p := by
    by_contra h
    push_neg at h
    have h2 : 2 ^ (1 + p).factorization 2 ≤ 1 + p := hle
    have h3 : 2 ^ (p + 1) ≤ 2 ^ (1 + p).factorization 2 :=
      Nat.pow_le_pow_right (by norm_num) h
    rw [show p + 1 = 1 + p from by omega] at h3
    -- 2^(1+p) > 1+p for p >= 1
    have h4 : 1 + p < 2 ^ (1 + p) := by
      have : 0 < 1 + p := by omega
      exact Nat.lt_two_pow_self
    omega
  omega
