import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3.H1
-- Credit: @dogaozden
-- A line through two of its points is determined by them. If v1 lay on pq then line[p,v1] = line[p,q]
-- would contain w; if v1 = v2 then line[w,v1] contains p and q, so it equals line[p,q], again containing w.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro F p q v1 v2 w hp hq hpq hv1 hv2 hw hwv1 hwv2 hwpq hw1 hw2
  have hpv1 : p ≠ v1 := by
    rintro rfl
    exact hp hv1
  have hqv2 : q ≠ v2 := by
    rintro rfl
    exact hq hv2
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have e1 : line[ℝ, w, v1] = line[ℝ, p, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hw1 (right_mem_affineSpan_pair ℝ p v1) hwv1
    have e2 : line[ℝ, w, v1] = line[ℝ, q, v1] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hw2 (right_mem_affineSpan_pair ℝ q v1) hwv1
    have hpL : p ∈ line[ℝ, w, v1] := by rw [e1]; exact left_mem_affineSpan_pair ℝ p v1
    have hqL : q ∈ line[ℝ, w, v1] := by rw [e2]; exact left_mem_affineSpan_pair ℝ q v1
    have e3 : line[ℝ, p, q] = line[ℝ, w, v1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
    apply hwpq
    rw [e3]
    exact left_mem_affineSpan_pair ℝ w v1
  · intro h
    have e : line[ℝ, p, v1] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ p q) h hpv1
    apply hwpq
    rw [← e]
    exact hw1
  · intro h
    have e : line[ℝ, q, v2] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ p q) h hqv2
    apply hwpq
    rw [← e]
    exact hw2
