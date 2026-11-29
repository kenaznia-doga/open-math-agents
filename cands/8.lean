import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3

namespace OMA.P_Erdos1052_seedroot

theorem aux : ∀ R : ℕ → ℕ → Prop,
    (∀ x y, R x y → y < x) →
    (∀ x y z, R x z → R y z → x = y) →
    ∀ r : ℕ, (∀ x, ¬ R x r) →
    ∀ q : ℕ, Relation.ReflTransGen R r q →
    ∀ t : ℕ, Relation.ReflTransGen R t q → t ≤ r := by
  intro R hdec huniq r hroot q hrq
  -- every vertex reachable from r is at most r
  have key : ∀ q, Relation.ReflTransGen R r q → q ≤ r := by
    intro q hq
    induction hq with
    | refl => exact le_refl r
    | tail _ hstep ih =>
      exact le_trans (le_of_lt (hdec _ _ hstep)) ih
  -- t is reachable from r: prepend path r -> q to reversed path t -> q
  have reach : Relation.ReflTransGen R r t := by
    have hsym : ∀ {x y}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact Relation.ReflTransGen.head hstep ih
    -- build path from r to t by going r -> q then q -> t
    have hqt : Relation.ReflTransGen R q t := hsym ‹Relation.ReflTransGen R t q›
    exact Relation.ReflTransGen.trans ‹Relation.ReflTransGen R r q› hqt
  exact key t reach

end OMA.P_Erdos1052_seedroot

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R3.H1 :=
  OMA.P_Erdos1052_seedroot.aux
