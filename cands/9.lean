import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace Erdos101R2H1R1H1R1H2R2H2

private lemma line_eq_of_mem {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hT : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {e f : S × S × S} (he : e ∈ T) (hf : f ∈ T)
    (h : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)]) : e = f :=
  hT he hf h

end Erdos101R2H1R1H1R1H2R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H2_R2.H2 := by
  intro δ hδ S T hS hT hTcard
  -- For each y, the map e ↦ e.1 is injective on the fiber over y, because
  -- two triples with the same first and second entry give the same line.
  have hinj : ∀ y : S, Set.InjOn (fun e : S × S × S => e.1)
      ((T.filter (fun e => e.2.1 = y)) : Set (S × S × S)) := by
    intro y e he f hf heq
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he hf
    obtain ⟨heT, he2⟩ := he
    obtain ⟨hfT, hf2⟩ := hf
    have h1 : e.1 = f.1 := heq
    have h2 : e.2.1 = f.2.1 := by rw [he2, hf2]
    have hline : line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] = line[ℝ, (f.1 : ℝ²), (f.2.1 : ℝ²)] := by
      rw [h1, h2]
    have := hT heT hfT hline
    exact this
  -- Hence image card = filter card for every y.
  have himg : ∀ y : S,
      ((T.filter (fun e => e.2.1 = y)).image (fun e => e.1)).card =
        (T.filter (fun e => e.2.1 = y)).card := by
    intro y
    exact Finset.card_image_of_injOn (fun e he f hf heq => hinj y he hf heq)
  -- Sum of fiber sizes is T.card.
  have hsum : ∑ y : S, (T.filter (fun e => e.2.1 = y)).card = T.card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.2.1)]
    · congr 1
      ext e
      simp
    · intro e _
      exact Finset.mem_univ _
  -- Average argument: some y has fiber size ≥ δ * |S|.
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := hS
    exact_mod_cast (show 0 < S.card by omega)
  by_contra hcon
  push Not at hcon
  -- hcon : ∀ y, (fiber y).card < δ * S.card  (as reals, negated version)
  -- Actually hcon : ∀ y₀, ¬ (δ*S.card ≤ fiber) ∨ ¬ (image card = fiber card)
  -- Since image card = fiber card always, we get fiber < δ * S.card for all y.
  have hlt : ∀ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ) < δ * (S.card : ℝ) := by
    intro y
    have h := hcon y
    rcases h with h | h
    · push Not at h
      exact h
    · exact absurd (himg y) h
  have hsumR : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) = (T.card : ℝ) := by
    have := hsum
    rw [← this]
    push_cast
    rfl
  have hbound : (∑ y : S, ((T.filter (fun e => e.2.1 = y)).card : ℝ)) <
      ∑ _y : S, δ * (S.card : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨⟨S.card - 1, by omega⟩, by simp [Finset.mem_univ]⟩
    · intro y _
      exact hlt y
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at hbound
  have : (T.card : ℝ) < (S.card : ℝ) * (δ * (S.card : ℝ)) := by
    rw [← hsumR]; exact hbound
  nlinarith [hTcard, hSpos, hδ]
