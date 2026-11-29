import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2
import Mathlib

open Erdos142

namespace OMA142H1

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

lemma r_pos {N : ℕ} (hN : 0 < N) : 0 < r 3 N := by
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ∞) := by
    intro T hT hTAP
    obtain ⟨a, d, hcard, hterms⟩ := hTAP
    have hmem : ∀ i < 3, a + i * d ∈ T := by
      intro i hi
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have h1 : a + 0 * d ∈ ({1} : Finset ℕ) := hT (hmem 0 (by norm_num))
    have h2 : a + 1 * d ∈ ({1} : Finset ℕ) := hT (hmem 1 (by norm_num))
    have h3 : a + 2 * d ∈ ({1} : Finset ℕ) := hT (hmem 2 (by norm_num))
    simp only [Finset.mem_singleton] at h1 h2 h3
    omega
  have h := card_le_r (k := 3) (N := N) (S := {1}) (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega) hfree
  simpa using h

end OMA142H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1_H2_R2.H1 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro m q hm _ _ f hf _
  refine ⟨1, fun _ => Finset.Icc 1 (2 ^ m), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_univ, Finset.biUnion_true]
    exact hx
  · intro i
    refine ⟨Finset.Subset.refl _, ?_⟩
    intro T hT hTAP
    obtain ⟨a, d, hcard, hterms⟩ := hTAP
    have hmem : ∀ i < 3, a + i * d ∈ T := by
      intro i hi
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have h1 : a + 0 * d ∈ Finset.Icc 1 (2 ^ m) := hT (hmem 0 (by norm_num))
    have h2 : a + 1 * d ∈ Finset.Icc 1 (2 ^ m) := hT (hmem 1 (by norm_num))
    have h3 : a + 2 * d ∈ Finset.Icc 1 (2 ^ m) := hT (hmem 2 (by norm_num))
    simp only [Finset.mem_Icc] at h1 h2 h3
    have hd : d = 0 := by omega
    rw [hcard, hd]
    norm_num
  · simp
