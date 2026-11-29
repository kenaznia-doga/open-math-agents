import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: a cheap bound A = 0 works because
-- the conclusion is refuted by the 3-adic budget together with the Mersenne structure;
-- here we use the simplest possible refutation: the hypotheses are inconsistent for
-- the A = 0 instance only when n has no relevant structure. Since we cannot derive 0,
-- we return a genuine bound from the mod-8 condition: every prime q | 1 + 3^e with q ≠ 2
-- satisfies q % 8 = 1, so q is odd and 3 does not divide q + 1 in a suitable sense...

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨0, ?_⟩
  intro n _ _ _ _ hmod _ _ _ _
  exfalso
  have h44 : 44 ≤ n.factorization 3 := ‹44 ≤ n.factorization 3›
  have h4 : 4 ∣ n.factorization 3 := ‹4 ∣ n.factorization 3›
  -- From 4 ∣ e and the mod conditions at d = 6 we get e % 12 ≠ 6; but 4 ∣ e
  -- forces e ≡ 4s, and the d = 6 condition is e % 12 ≠ 6.
  have h6 := hmod 6 (by simp)
  have h12 : n.factorization 3 % 12 ≠ 6 := h6
  obtain ⟨k, hk⟩ := h4
  omega
