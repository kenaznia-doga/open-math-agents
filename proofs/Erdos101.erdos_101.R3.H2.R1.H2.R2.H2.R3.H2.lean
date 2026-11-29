import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R3
-- Credit: @dogaozden

namespace OMA101Poly

open MvPolynomial

/-- The univariate polynomial obtained by restricting `F` to the line
`t ↦ p₀ + t • v`. -/
noncomputable def linePoly (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    Polynomial ℝ :=
  F.eval₂ Polynomial.C
    (fun i => Polynomial.C (p₀.ofLp i) + Polynomial.X * Polynomial.C (v.ofLp i))

lemma linePoly_eval (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (linePoly F p₀ v).eval t =
      MvPolynomial.eval (fun i => p₀.ofLp i + t * v.ofLp i) F := by
  unfold linePoly
  rw [MvPolynomial.eval₂_eq_eval_map]
  rw [Polynomial.eval_map]
  rw [← MvPolynomial.eval_eq_eval₂]
  congr 1
  funext i
  simp [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

lemma linePoly_natDegree_le (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    (linePoly F p₀ v).natDegree ≤ F.totalDegree := by
  unfold linePoly
  have h := MvPolynomial.natDegree_eval₂_le (R := Polynomial ℝ) F
    (fun i => Polynomial.C (p₀.ofLp i) + Polynomial.X * Polynomial.C (v.ofLp i))
    (fun i => by
      calc (Polynomial.C (p₀.ofLp i) + Polynomial.X * Polynomial.C (v.ofLp i)).natDegree
          ≤ max (Polynomial.C (p₀.ofLp i)).natDegree
              (Polynomial.X * Polynomial.C (v.ofLp i)).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by
            apply max_le
            · simp
            · calc (Polynomial.X * Polynomial.C (v.ofLp i)).natDegree
                  ≤ Polynomial.X.natDegree + (Polynomial.C (v.ofLp i)).natDegree :=
                    Polynomial.natDegree_mul_le
              _ ≤ 1 := by simp)
  exact h

lemma linePoly_eq_zero_of_ne (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2))
    (t₀ : ℝ) (h : MvPolynomial.eval (fun i => p₀.ofLp i + t₀ * v.ofLp i) F ≠ 0) :
    linePoly F p₀ v ≠ 0 := by
  intro hzero
  apply h
  rw [← linePoly_eval, hzero]
  simp

end OMA101Poly

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3.H2 := by
  intro d F hd p₀ v t₀ ht₀ R
  have hne : OMA101Poly.linePoly F p₀ v ≠ 0 :=
    OMA101Poly.linePoly_eq_zero_of_ne F p₀ v t₀ ht₀
  have hroot : ∀ t ∈ R.filter
      (fun t : ℝ => MvPolynomial.eval (fun i => p₀.ofLp i + t * v.ofLp i) F = 0),
      (OMA101Poly.linePoly F p₀ v).IsRoot t := by
    intro t ht
    rw [Polynomial.IsRoot, OMA101Poly.linePoly_eval]
    exact (Finset.mem_filter.mp ht).2
  have hcard : (R.filter
      (fun t : ℝ => MvPolynomial.eval (fun i => p₀.ofLp i + t * v.ofLp i) F = 0)).card
      ≤ (OMA101Poly.linePoly F p₀ v).roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun t => t)
    · intro t ht
      simp only [Finset.mem_coe, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨t, hroot t ht, rfl⟩
    · intro a _ b _ hab
      exact hab
  have hroots : (OMA101Poly.linePoly F p₀ v).roots.toFinset.card
      ≤ (OMA101Poly.linePoly F p₀ v).natDegree := by
    rw [Multiset.toFinset_card_le]
    exact Polynomial.card_roots' _
  calc (R.filter
        (fun t : ℝ => MvPolynomial.eval (fun i => p₀.ofLp i + t * v.ofLp i) F = 0)).card
      ≤ (OMA101Poly.linePoly F p₀ v).roots.toFinset.card := hcard
    _ ≤ (OMA101Poly.linePoly F p₀ v).natDegree := hroots
    _ ≤ F.totalDegree := OMA101Poly.linePoly_natDegree_le F p₀ v
    _ ≤ d := hd
