import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2
import Mathlib

open EuclideanGeometry
open scoped Classical BigOperators

namespace Erdos101R1H1R2H2

private lemma exists_linear_nonzero_on_finset (S : Finset ℝ²) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 1 ∧
      ∀ p ∈ S, eval (fun i => p i) F ≠ 0 := by
  classical
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨MvPolynomial.C (1 : ℝ) + MvPolynomial.C t * MvPolynomial.X 1 - MvPolynomial.X 0, ?_, ?_, ?_⟩
  · intro h
    have h1 : MvPolynomial.coeff (Finsupp.single 0 1) (MvPolynomial.C (1 : ℝ) + MvPolynomial.C t * MvPolynomial.X 1 - MvPolynomial.X 0) = 0 := by rw [h]; simp
    simp at h1
  · compute_degree!
  · intro p hp
    simp only [map_add, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    intro heq
    have hpt : p 0 + t * p 1 = 1 := by linarith
    by_cases h1 : p 1 = 0
    · have h0 : p 0 = 1 := by rw [h1] at hpt; linarith
      have hmem : (1 : ℝ) ∈ bad := by
        refine Finset.mem_image.mpr ⟨(p, p), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hp, hp⟩
        · simp only
          rw [h0, h1]
          norm_num
      exact ht hmem
    · have hsub : p 1 - 0 ≠ 0 := by simpa using h1
      have ht_eq : t = (0 - p 0) / (p 1 - 0) := by
        rw [eq_div_iff hsub]
        linarith
      have hmem : t ∈ bad := by
        refine Finset.mem_image.mpr ⟨(p, 0), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hp, by simp⟩
        · simp only
          rw [ht_eq]
      exact ht hmem

end Erdos101R1H1R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro η hη
  refine ⟨1, 1, by norm_num, 0, ?_⟩
  intro S W0 W1 W2 W3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨F, hF, hdeg, hne⟩ := Erdos101R1H1R2H2.exists_linear_nonzero_on_finset S
  refine ⟨F, hF, hdeg, ?_⟩
  have hzero : W0.filter (fun p => eval (fun i => p i) F = 0) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro p hp
    exact fun h => hne p hp h
  rw [hzero]
  simp
