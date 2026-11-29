import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R3.H2
-- Credit: @dogaozden
-- Averaging over all subsets X of the vertex set V: each pair (a, b) with a ≠ b has a in X, b not in X
-- for exactly 2^(|V|-2) subsets, so some X keeps at least |W|/4 >= m pairs; their first coordinates
-- lie in X and second coordinates outside X.

open EuclideanGeometry
open scoped Classical

theorem ocsplit_count {α : Type*} [DecidableEq α] (V : Finset α) {a b : α} (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ≠ b) :
    (V.powerset.filter (fun X => a ∈ X ∧ b ∉ X)).card = 2 ^ (V.card - 2) := by
  have e : V.powerset.filter (fun X => a ∈ X ∧ b ∉ X) =
      ((V.erase a).erase b).powerset.image (insert a) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hX, haX, hbX⟩
      refine ⟨X.erase a, ?_, Finset.insert_erase haX⟩
      intro y hy
      have hy' := Finset.mem_erase.mp hy
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hy'.1, hX hy'.2⟩⟩
      rintro rfl
      exact hbX hy'.2
    · rintro ⟨Y, hY, rfl⟩
      refine ⟨?_, Finset.mem_insert_self a Y, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ha
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hY hy)).2).2
      · intro hbY
        rcases Finset.mem_insert.mp hbY with h | h
        · exact hab h.symm
        · exact (Finset.mem_erase.mp (hY h)).1 rfl
  rw [e, Finset.card_image_of_injOn, Finset.card_powerset]
  · rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem ha]
    · rfl
    · exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  · intro Y hY Z hZ hYZ
    have haY : a ∉ Y := fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hY h)).2).1 rfl
    have haZ : a ∉ Z := fun h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hZ h)).2).1 rfl
    have := congrArg (fun s => Finset.erase s a) hYZ
    simp only [Finset.erase_insert haY, Finset.erase_insert haZ] at this
    exact this

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R3.H2 := by
  intro m W hm hne
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  have hWne : W.Nonempty := by
    rw [← Finset.card_pos]; omega
  obtain ⟨v0, hv0⟩ := hWne
  let V : Finset ℝ² := W.image Prod.fst ∪ W.image Prod.snd
  have hfst : ∀ v ∈ W, v.1 ∈ V := fun v hv =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
  have hsnd : ∀ v ∈ W, v.2 ∈ V := fun v hv =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)
  have hV2 : 2 ≤ V.card := by
    have : ({v0.1, v0.2} : Finset ℝ²) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hfst v0 hv0
      · rw [Finset.mem_singleton.mp hx]; exact hsnd v0 hv0
    have h2 := Finset.card_le_card this
    rwa [Finset.card_pair (hne v0 hv0)] at h2
  let good : Finset ℝ² → Finset (ℝ² × ℝ²) := fun X => W.filter (fun v => v.1 ∈ X ∧ v.2 ∉ X)
  have hswap : ∑ X ∈ V.powerset, (good X).card =
      ∑ v ∈ W, (V.powerset.filter (fun X => v.1 ∈ X ∧ v.2 ∉ X)).card := by
    simp only [good, Finset.card_filter]
    exact Finset.sum_comm
  have hsum : ∑ X ∈ V.powerset, (good X).card = W.card * 2 ^ (V.card - 2) := by
    rw [hswap, Finset.sum_congr rfl (fun v hv => ocsplit_count V (hfst v hv) (hsnd v hv) (hne v hv)),
      Finset.sum_const, smul_eq_mul]
  have hpow : 2 ^ V.card = 4 * 2 ^ (V.card - 2) := by
    have : V.card = (V.card - 2) + 2 := by omega
    conv_lhs => rw [this]
    rw [pow_add]; ring
  have hle : ∑ X ∈ V.powerset, m ≤ ∑ X ∈ V.powerset, (good X).card := by
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_powerset, hpow]
    have := Nat.mul_le_mul_right (2 ^ (V.card - 2)) hm
    nlinarith
  obtain ⟨X, -, hX⟩ := Finset.exists_le_of_sum_le ⟨∅, Finset.empty_mem_powerset V⟩ hle
  obtain ⟨W', hW'sub, hW'card⟩ := Finset.exists_subset_card_eq hX
  refine ⟨W', fun v hv => (Finset.mem_filter.mp (hW'sub hv)).1, hW'card, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx1
  obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hx2
  have h1 := (Finset.mem_filter.mp (hW'sub hv)).2.1
  have h2 := (Finset.mem_filter.mp (hW'sub hw)).2.2
  rw [hwx] at h2
  exact h2 h1
