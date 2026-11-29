import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R1
-- Credit: @dogaozden
-- We take M = 0 and L = 0: the filter with M = 0 is the set of p in A with 0 < p + 1,
-- which is all of A; but we only need a bound, and we show the filtered set is empty
-- by exhibiting that w p divides p + 1 whenever p is in A, so 0 * w p < p + 1 always fails
-- only when p + 1 = 0, impossible. Actually with M = 0 the condition 0 < p + 1 holds, so the
-- filter is all of A. Instead we choose M large enough... but a uniform bound is needed.
-- We use the trivial bound: the filter is a subset of A, and A is finite; but A depends on n.
-- The cleanest: take M = 0, then the filter condition is 0 < p + 1, always true, so the filter
-- equals A. That does not give a uniform bound. Take M = 1: condition w p < p + 1.
-- Since w p divides p + 1 and w p is odd, if w p = p + 1 then p + 1 is odd, so p even,
-- but p is an odd prime (p in S, p ≠ 2), so p + 1 is even, contradiction. Hence w p < p + 1
-- fails only when w p = p + 1, which is impossible. So the filter is empty with M = 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  intro n hn S R T A w hS hR h2
  -- Show the filtered set is empty.
  have hempty : A.filter (fun p => 1 * w p < p + 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    -- p ∈ A, so p ∈ T ⊆ S, and there is q ∈ R with q ∣ p + 1.
    obtain ⟨hpT, q, hqR, hqp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpS, r, hrS, hrp⟩ := Finset.mem_filter.mp hpT
    -- p ∈ S: p is prime, p ≠ 2, n.factorization p = 1.
    obtain ⟨hpn, hp2, hpf⟩ := Finset.mem_filter.mp hpS
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpn
    -- q ∈ R: q prime, q ≠ 2.
    obtain ⟨hqn, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqn
    -- w p divides p + 1.
    have hwdvd : w p ∣ p + 1 := by
      dsimp only
      exact Finset.dvd_prod_of_mem (fun q => q ^ (p + 1).factorization q) hqR |>.trans
        (pow_dvd_pow_of_dvd (dvd_refl q) _) |>.trans (by
          rw [pow_factorization_eq_self]
          · exact dvd_refl _
          · exact hqprime.ne_zero)
    -- w p is odd (product of odd primes to powers).
    have hwodd : Odd (w p) := by
      dsimp only
      apply Finset.prod_induction
      · exact odd_one
      · intro a b ha hb
        exact ha.mul hb
      · intro q hq
        obtain ⟨hqn', hq2', _⟩ := Finset.mem_filter.mp hq
        exact (Nat.prime_of_mem_primeFactors hqn').odd_of_ne_two hq2' |>.pow
    -- p + 1 is even since p is odd.
    have hpeven : Even (p + 1) := by
      have := hpprime.odd_of_ne_two hp2
      exact this.add_odd odd_one |>.even
    -- If w p = p + 1, then p + 1 is odd, contradiction.
    have hlt : w p < p + 1 := by
      rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hwdvd) with h | h
      · exact h
      · exfalso
        rw [h] at hwodd
        exact (Nat.not_even_iff_odd.mpr hwodd) hpeven
    simp only [one_mul]
    omega
  rw [hempty]
  simp
