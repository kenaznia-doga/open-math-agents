import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2

namespace OMA.Helpers.E1052H3R2H3

theorem prod_ge_of_each_ge {A : Finset ℕ} {f g : ℕ → ℚ}
    (h : ∀ p ∈ A, g p ≤ f p) (hf : ∀ p ∈ A, 0 ≤ g p) :
    ∏ p ∈ A, g p ≤ ∏ p ∈ A, f p :=
  Finset.prod_le_prod (fun p hp => hf p hp) h

theorem S_prod_ratio {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = (∏ p ∈ S, (1 + p)) / (∏ p ∈ S, p) := by
  have hne : ((∏ p ∈ S, (p : ℚ))) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact Nat.cast_ne_zero.mpr (by have := hS p hp; omega)
  rw [eq_div_iff hne, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hS p hp; omega)
  field_simp

end OMA.Helpers.E1052H3R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  classical
  refine ⟨1, ?_⟩
  intro n _hn
  dsimp only
  intro S R _h4 _h1 _hsum _heven _hmod3 hcard _hge hlt hSratio
  have hSpos : ∀ p ∈ S, 0 < p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    exact Nat.pos_of_ne_zero (Nat.prime_of_mem_primeFactors hp').ne_zero
  have hRpos : ∀ q ∈ R, 0 < q := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    exact Nat.pos_of_ne_zero (Nat.prime_of_mem_primeFactors hq').ne_zero
  have hRnonneg : ∀ q ∈ R, (0 : ℚ) ≤ 1 + ((q : ℚ) ^ n.factorization q)⁻¹ := by
    intro q hq
    have : (0 : ℚ) < (q : ℚ) ^ n.factorization q := by
      apply pow_pos
      exact_mod_cast hRpos q hq
    have := inv_nonneg.mpr (le_of_lt this)
    linarith
  have hRle1 : ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) ≤ 1 := by
    have hone : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ ∏ q ∈ R, (1 : ℚ) := by
      refine Finset.prod_le_prod (fun q hq => by linarith [hRnonneg q hq]) ?_
      intro q hq
      have : (0 : ℚ) < (q : ℚ) ^ n.factorization q := by
        apply pow_pos
        exact_mod_cast hRpos q hq
      have hpos : 0 < ((q : ℚ) ^ n.factorization q)⁻¹ := inv_pos.mpr this
      linarith
    simpa using hone
  have hSprod_ratio := OMA.Helpers.E1052H3R2H3.S_prod_ratio hSpos
  have hSprod_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast hSpos p hp
  have hSprod1_pos : (0 : ℚ) < ∏ p ∈ S, ((1 + p : ℕ) : ℚ) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast Nat.succ_pos p
  rw [hSprod_ratio] at hlt
  have hcast : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) = ∏ p ∈ S, ((1 + p : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [hcast] at hlt
  -- hlt : (∏ (1 + p) : ℚ) / (∏ p : ℚ) < 2
  have hdiv : ((∏ p ∈ S, ((1 + p : ℕ) : ℚ)) : ℚ) / (∏ p ∈ S, (p : ℚ)) < 2 := hlt
  have hSprod_lt : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) < 2 * (∏ p ∈ S, (p : ℚ)) := by
    rw [div_lt_iff₀ hSprod_pos] at hdiv
    linarith
  have hSratio_lt : (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    rw [hSprod_ratio]
    rw [div_lt_iff₀ hSprod_pos]
    linarith
  have hcomb : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 := by
    calc _ ≤ 1 * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := by
          apply mul_le_mul_of_nonneg_right hRle1
          apply Finset.prod_nonneg
          intro p hp
          have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hSpos p hp
          have := inv_nonneg.mpr (le_of_lt this)
          linarith
      _ = (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) := one_mul _
      _ < 2 := hSratio_lt
  -- now R.card ≤ 1, since product over R of factors >= 1, and S factor > 0
  have hSfac_pos : (0 : ℚ) < ∏ p ∈ S, (1 + (p : ℚ)⁻¹) := by
    apply Finset.prod_pos
    intro p hp
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hSpos p hp
    have := inv_pos.mpr this
    linarith
  by_contra hR
  push_neg at hR
  -- R.card ≥ 2
  have hRge : 2 ≤ R.card := by omega
  obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have hq1pos : (0 : ℚ) < (q1 : ℚ) ^ n.factorization q1 := by
    apply pow_pos; exact_mod_cast hRpos q1 hq1
  have hq2pos : (0 : ℚ) < (q2 : ℚ) ^ n.factorization q2 := by
    apply pow_pos; exact_mod_cast hRpos q2 hq2
  have hRfac_ge : (4 : ℚ) ≤ ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
    have hmem1 : (1 + ((q1 : ℚ) ^ n.factorization q1)⁻¹) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
      apply Finset.single_le_prod (fun q hq => hRnonneg q hq)
      exact hq1
    have hmem2 : (1 + ((q2 : ℚ) ^ n.factorization q2)⁻¹) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) := by
      apply Finset.single_le_prod (fun q hq => hRnonneg q hq)
      exact hq2
    have h1 : 1 ≤ (1 + ((q1 : ℚ) ^ n.factorization q1)⁻¹) := by
      have : 0 < ((q1 : ℚ) ^ n.factorization q1)⁻¹ := inv_pos.mpr hq1pos
      linarith
    have h2 : 1 ≤ (1 + ((q2 : ℚ) ^ n.factorization q2)⁻¹) := by
      have : 0 < ((q2 : ℚ) ^ n.factorization q2)⁻¹ := inv_pos.mpr hq2pos
      linarith
    nlinarith
  nlinarith [hcomb, hSfac_pos, hRfac_ge]
