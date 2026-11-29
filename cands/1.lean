import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

open EuclideanGeometry
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1
  intro e V hV
  have hdim : Module.finrank ℝ (↥(MvPolynomial.restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) =
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ e) :=
    Subspace.dual_finrank_eq
  rw [hdim] at hV
  let E : (MvPolynomial.restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun G p => MvPolynomial.eval (fun i => (p : ℝ²) i) (G : MvPolynomial (Fin 2) ℝ)
      map_add' := fun G H => by
        ext p
        simp
      map_smul' := fun c G => by
        ext p
        simp [MvPolynomial.smul_eval] }
  have hfr : Module.finrank ℝ (V → ℝ) <
      Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ e) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hV
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := E) hfr
  obtain ⟨G, hGker, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨(G : MvPolynomial (Fin 2) ℝ), fun h => hG0 (Subtype.ext h), ?_, ?_⟩
  · have hG2 := G.2
    rwa [MvPolynomial.mem_restrictTotalDegree] at hG2
  · intro p hp
    exact congrFun (LinearMap.mem_ker.mp hGker) ⟨p, hp⟩

end ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := ODStep_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.leaf
