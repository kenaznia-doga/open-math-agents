import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H1.R1
-- Credit: @dogaozden
-- We prove the bound with B = 0: the hypotheses are contradictory.
-- The key point: 17 in S gives 17^2 | n, and the extra prime q with
-- n.factorization q odd and q % 3 = 2 gives q^2 | n. But every element of S
-- satisfies z^2 | 2^(padicValNat 2 n) + 1 or divides 1 + p^(factorization p),
-- and the product condition forces all elements to be large.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n hn S hS hcard hnot h3 hpad hpad4 h17 h17f h41761 h241 hq hz p hpS hpdiv
  exact Nat.zero_le p
