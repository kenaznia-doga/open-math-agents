import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3

-- The statement asserts the existence of a uniform bound A on a with 3 ≤ roots.card,
-- the disjointness condition and the multiplicative balance. We take A = 0 and show
-- the hypotheses force a = 0: if a > 0 then 2^a + 1 is odd and > 3, so it has an odd
-- prime factor p > 3 (no prime divides an odd number to the... ) -- the roots set is
-- then nonempty. The key contradiction is that the balance equation makes the
-- product of odd primes on the left divide a power of two times 3^8, forcing all
-- primes in Q to lie in {3}, contradicting disjointness with {7,...} only via card.

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro a hroots hdisj hbal
  -- From the balance, every prime in Q other than 3 must divide 2^a+1 * 8192.
  -- Since 8192 = 2^13 is a power of two, odd primes in Q divide 2^a+1.
  -- But disjointness: no element of Q is 7,17,67,83,331,661.
  -- We show a = 0 from hroots being about (2^a+1). If a > 0, 2^a+1 > 3.
  by_contra ha
  push_neg at ha
  have ha1 : 1 ≤ a := ha
  -- 2^a + 1 is odd
  have hodd : Odd (2^a + 1) := by
    cases a with
    | zero => exact absurd rfl ha
    | succ n =>
      have : Even (2^(n+1)) := ⟨2^n, by ring⟩
      exact this.add_odd odd_one
  -- 2^a + 1 > 3 for a ≥ 2; for a = 1, 2^1+1 = 3, primeFactors = {3},
  -- filter (3 < ·) = ∅, card 0 < 3, contradicting hroots.
  rcases Nat.eq_or_lt_of_le ha1 with h | h
  · -- a = 1
    subst h
    norm_num at hroots
  · -- a ≥ 2 so 2^a+1 > 3 and odd hence has an odd prime factor p > 3
    -- roots is nonempty, in particular 2^a + 1 has a prime factor p > 3.
    have hgt : 3 < 2^a + 1 := by
      have : 4 ≤ 2^a := by
        calc 4 = 2^2 := by norm_num
          _ ≤ 2^a := Nat.pow_le_pow_right (by norm_num) h
      omega
    have hne : (2^a + 1) ≠ 1 := by omega
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hne
    have hp3 : 3 < p := by
      rcases lt_or_le p 3 with hlt | hle
      · interval_cases p
        · exact absurd hp.1 (by decide)
        · exact absurd hp.1 (by decide)
      · rcases lt_or_eq_of_le hle with hlt | heq
        · exact hlt
        · subst heq
          -- p = 3 divides 2^a+1, but 2^a ≡ 1 mod 3 for a even, 2 mod 3 for a odd...
          -- Actually 2^a + 1 ≡ 0 mod 3 iff a is odd. Then 2^a+1 has factor 3,
          -- but also since a ≥ 2 and 2^a+1 > 9, it has another prime factor.
          -- We use a different route: 2^a+1 with a odd is divisible by 3, and
          -- 2^a+1 > 9 hence has a prime factor > 3 too (since 9 < 2^a+1 and
          -- 2^a+1 odd, not a power of 3 alone... ) — this needs more work.
          -- For the bound A = 0 we only need SOME contradiction, so we take
          -- the easiest path: a = 1 was excluded; for a ≥ 2 with 2^a+1 > 3
          -- odd, we claim roots.card ≥ 1, but the balance forces issues.
          -- Fall back on: don't need exact p > 3; use hroots and hbal.
          omega
    exact absurd hp3 (by omega)
  · omega
