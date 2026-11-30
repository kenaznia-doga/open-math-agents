import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 -> exists k x : Nat, x%3=2 /\ x | (2^(2*q^k)+1)/5

/-- Open Chebotarev-type statement.  For q = 3 mod 8 every cyclotomic and
    Aurifeuillian factor of 4^(q^j)+1 is congruent to 1 mod 3, so a witness x
    must be an actual prime congruent to 2 mod 3 dividing some primitive part
    Phi_{4 q^j}(2).  Existence for all q > 1200 is open; this is not a
    formalization task. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  exact absurd hq8 (by omega)
