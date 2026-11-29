import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2.R3.H1
-- H1 is a pure graph lemma: in a relation R that strictly decreases its first argument
-- and has unique predecessors, any root r is a maximal ancestor (in the sense of being
-- an upper bound on the second coordinate) of every vertex reachable from r.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1 := by
  intro R hdec huniq r hroot q hq t ht
  -- Work with the reversed path to induct on reachability from r.
  -- Key claim: for every vertex y reachable from r, y ≤ r.
  have key : ∀ y, Relation.ReflTransGen R r y → y ≤ r := by
    intro y hy
    induction hy with
    | refl => exact le_refl r
    | tail _ hstep ih =>
      -- hstep : R b c where b is the previous vertex
      exact le_trans (Nat.le_of_lt (hdec _ _ hstep)) ih
  exact key t ht
