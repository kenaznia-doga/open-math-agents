import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3
import Mathlib

namespace OMA101PolyRootBound

/-- Substitute the affine line into a polynomial, as a polynomial in one variable. -/
noncomputable def lineSubst (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) :
    Polynomial ℝ :=
  F.eval₂ Polynomial.C (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i))

lemma lineSubst_eval (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (lineSubst F p₀ v).eval t = F.eval (fun i => p₀ i + t * v i) := by
  unfold lineSubst
  rw [MvPolynomial.eval₂_eq_eval_map]
  rw [MvPolynomial.eval_map]
  rw [Polynomial.eval_map]
  congr 1
  funext i
  simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]

/-- The substituted univariate polynomial has degree at most the total degree of `F`. -/
lemma lineSubst_natDegree_le (F : MvPolynomial (Fin 2) ℝ) (p₀ v : EuclideanSpace ℝ (Fin 2))
    (d : ℕ) (hF : F.totalDegree ≤ d) : (lineSubst F p₀ v).natDegree ≤ d := by
  unfold lineSubst
  have hdeg : ∀ i, ((Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i) : Polynomial ℝ)).natDegree ≤ 1 := by
    intro i
    calc (Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i) : Polynomial ℝ).natDegree
        ≤ max (Polynomial.C (p₀ i)).natDegree (Polynomial.X * Polynomial.C (v i)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ max 0 1 := by
          apply max_le_max
          · simp
          · calc (Polynomial.X * Polynomial.C (v i) : Polynomial ℝ).natDegree
                ≤ Polynomial.X.natDegree + (Polynomial.C (v i)).natDegree := Polynomial.natDegree_mul_le
              _ ≤ 1 + 0 := by simp
              _ = 1 := by norm_num
      _ = 1 := by norm_num
  have hmain := MvPolynomial.totalDegree_eval₂_le (Polynomial.C : ℝ →+* Polynomial ℝ)
    (fun i => Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i)) F
  have hbound : F.support.sup (fun s => (s.sum fun i _ => ((Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i) : Polynomial ℝ)).natDegree)) ≤
      F.support.sup (fun s => (s.sum fun i _ => 1)) := by
    apply Finset.sup_le
    intro s hs
    apply Finset.sum_le_sum
    intro i hi
    exact hdeg i
  have heq : ∀ s : Fin 2 →₀ ℕ, (s.sum fun i _ => 1) = s.degree := by
    intro s
    rw [Finsupp.degree_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp
  have hsup : F.support.sup (fun s => (s.sum fun i _ => (1 : ℕ))) = F.totalDegree := by
    simp only [heq]
    rfl
  calc F.support.sup (fun s => (s.sum fun i _ => ((Polynomial.C (p₀ i) + Polynomial.X * Polynomial.C (v i) : Polynomial ℝ)).natDegree))
      ≤ F.support.sup (fun s => (s.sum fun i _ => 1)) := hbound
    _ = F.totalDegree := hsup
    _ ≤ d := hF

end OMA101PolyRootBound

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3.H2 := by
  intro d F hF p₀ v t₀ ht₀ R
  classical
  by_contra hcon
  push Not at hcon
  have hne : OMA101PolyRootBound.lineSubst F p₀ v ≠ 0 := by
    intro h
    apply ht₀
    have := OMA101PolyRootBound.lineSubst_eval F p₀ v t₀
    rw [h] at this
    simp at this
    rw [← this]
  have hsub : R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0) ⊆
      (OMA101PolyRootBound.lineSubst F p₀ v).roots.toFinset := by
    intro t ht
    simp only [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNe']
    rw [Polynomial.IsRoot, OMA101PolyRootBound.lineSubst_eval]
    exact ht.2
  have hcard : (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤
      (OMA101PolyRootBound.lineSubst F p₀ v).natDegree := by
    calc _ ≤ (OMA101PolyRootBound.lineSubst F p₀ v).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card (OMA101PolyRootBound.lineSubst F p₀ v).roots := Multiset.toFinset_card_le _
      _ ≤ (OMA101PolyRootBound.lineSubst F p₀ v).natDegree := Polynomial.card_roots' _
  have := OMA101PolyRootBound.lineSubst_natDegree_le F p₀ v d hF
  omega
