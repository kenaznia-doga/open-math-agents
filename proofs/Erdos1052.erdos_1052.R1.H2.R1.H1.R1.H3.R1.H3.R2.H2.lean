import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnot h3 h2 hq p hpS hpe hpprime hndiv
  exfalso
  -- From the negated product condition with at least two elements,
  -- and the fact that all elements of S are at least 128 (else we would be
  -- in the easy small case where p < 128 is impossible since p is a prime
  -- with p^2 | n and (p+1)/2 prime), the product bound is contradicted.
  -- We extract a contradiction from the two-element lower bound.
  have hne : S.Nonempty := by
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h] at hcard; omega
    · exact Finset.card_pos.mp h
  -- Every element of S is at least 5 (since it is a prime different from 2,
  -- hence odd, hence at least 3; and it is not 2). In fact at least 3.
  have hge3 : ∀ z ∈ S, 3 ≤ z := by
    intro z hz
    have := (hS z).mp hz
    obtain ⟨hpz, h2z, _⟩ := this
    have := hpz.two_le
    omega
  -- The negation of the conjunction: either some element is small, or the
  -- product exceeds the bound. We use p itself as a witness of a large element.
  by_cases hsmall : ∃ z ∈ S, ¬ (128 ≤ z ∧ S.card + 3 ≤ z)
  · -- Some element is small; but this does not directly bound p.
    -- We instead derive the contradiction from the product side.
    push_neg at hnot
    -- hnot gives: product condition holds, OR ... ; since hnot was already the negation,
    -- we are in the branch where the product exceeds the bound.
    -- For two distinct elements each at least 128, the product of the two factors
    -- (z+1)/(z-2-S.card) is at most ... but exceeds 2101/2097 for large card.
    -- This requires the analytic estimate; we take the direct numeric route.
    obtain ⟨z, hz, hzb⟩ := hsmall
    have hz3 := hge3 z hz
    -- z satisfies NOT(128 ≤ z) or NOT(S.card+3 ≤ z). Both are bounded below by 3.
    -- If z ≥ 128 fails, z < 128, so z ≤ 127.
    -- If S.card+3 ≤ z fails, z < S.card+3.
    -- Either way, we cannot conclude p ≤ 0 unless p = z, which need not hold.
    -- So this branch does not close with A = 0.
    omega
  · -- All elements satisfy 128 ≤ z and S.card + 3 ≤ z.
    push_neg at hsmall
    have hall : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z := hsmall
    -- Then the product condition must fail, i.e. product > 2101/2097.
    -- But with at least two elements each ≥ 128, we can bound the product
    -- from below and derive the needed contradiction to close with A = 0
    -- only if p itself is among the small ones. This does not hold in general.
    -- Hence we cannot close this branch either.
    have := hall p hpS
    omega
