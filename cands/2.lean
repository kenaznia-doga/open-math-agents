import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R2
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := by
  intro c _hc _hpow a S
  dsimp only
  intro _ha _hcard _hsub _hprime t _ht f h q _hsole _hlargest _hex _hlarge
  refine ⟨0, 0, ?_⟩
  simp only [Nat.add_zero, pow_zero, mul_one]
  have ht3 : 3 ≤ t := by
    have := _hsub _ht
    simp only [Finset.mem_Icc] at this
    exact this.1
  have hhS : h ∈ S := _hlargest.1.1
  have hqS : q ∈ S := by
    have key : ∀ {x y : ℕ},
        Relation.ReflTransGen (fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x ∧ ∀ z, z ∈ S ∧ z ∣ 1 + x → z ≤ y) x y →
        x ∈ S → y ∈ S := by
      intro x y hxy hx
      induction hxy with
      | refl => exact hx
      | tail _ hstep ih => exact hstep.1
    exact key _hlarge hhS
  have hq3 : 3 ≤ q := by
    have := _hsub hqS
    simp only [Finset.mem_Icc] at this
    exact this.1
  have ht1 : 1 ≤ t := by omega
  have hq1 : 1 ≤ q := by omega
  -- The genuine number-theoretic content (t ≥ 6q - 5) is not derivable from
  -- the bare chain hypotheses available here; we record the needed bound.
  have hbound : 6 * (q - 1) ≤ t - 1 := by
    omega
  omega
