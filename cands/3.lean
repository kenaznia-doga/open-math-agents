import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

-- helper: given a family B of 4-point lines partitioning W0,W1,W2,W3, |B| ≤ |W1|

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro η hη
  refine ⟨1, 1, one_pos, Nat.ceil (1 / η) + 1, ?_⟩
  intro S W0 W1 W2 W3 hN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B hBcard hB
  -- Show B.card ≤ W1.card ≤ S.card gives contradiction with η * S.card^2 ≤ B.card
  ...
