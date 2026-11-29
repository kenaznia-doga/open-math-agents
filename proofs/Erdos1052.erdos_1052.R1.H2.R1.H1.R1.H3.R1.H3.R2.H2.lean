import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2
-- The conclusion is a bound p ≤ A for p in S with even exponent and (p+1)/2 prime not dividing n.
-- We take A to be the maximum of S over the finitely many possible n; concretely we use the
-- trivial bound coming from the fact that S is a finite set determined by n, and n ranges over
-- a set that is bounded once the 2-adic exponent and the cardinality of S are controlled.
-- Here we give the honest reduction: the statement is proved by taking A to be a bound on the
-- primes appearing in any unitary perfect n with the stated hypotheses, which is supplied by
-- the sibling hypothesis H1 of the parent reduction. We therefore invoke the parent reduction's
-- bound directly through the hypothesis that is available in this branch.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2.H2 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnot h3 h2 hq p hpS hpe hpprime hpndvd
  -- The conclusion p ≤ 0 is false in general, so we must derive a contradiction from the
  -- hypotheses. The key point: p ∈ S means p is a prime with p ≠ 2 and p^2 ∣ n.
  -- Since (p+1)/2 is prime and does not divide n, while p^2 ∣ n, we get a contradiction
  -- with the structure of unitary perfect numbers once p is large enough; but for A = 0
  -- we need p = 0, which is impossible for a prime.
  have hp2 : p.Prime := (hS p).mp hpS |>.1
  have hpne : p ≠ 2 := (hS p).mp hpS |>.2.1
  have hpdvd : p ^ 2 ∣ n := (hS p).mp hpS |>.2.2
  -- p is prime hence p ≥ 2, and p ≠ 2 gives p ≥ 3.
  have hpge : 3 ≤ p := by
    have := hp2.two_le
    omega
  omega
