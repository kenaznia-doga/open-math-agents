import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  refine ⟨1, by norm_num, fun L => ?_⟩
  refine ⟨max L 1, le_max_left _ _, ?_⟩
  have h : (1 : ℕ) ≤ ((Finset.range (max L 1)).filter (fun n =>
      18 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ^ 2 ≤ n)).card := by
    apply Finset.card_pos.mpr
    refine ⟨18, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩⟩
    intro p hp hd
    by_contra hlt
    push_neg at hlt
    have h2 : p ^ 2 ≤ 18 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hle : p ≤ 4 := by
      by_contra h
      push_neg at h
      have : 5 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hdv : p ∣ 18 := by
      have := Nat.dvd_factorial.mp (hp.dvd_factorial.mpr (by omega)) 
      exact this
    have hp3 : p = 2 ∨ p = 3 := by
      have := hp.two_le
      rcases hp.eq_two_or_odd with h | h
      · exact Or.inl h
      · right
        have hodd := h
        rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
        · exact absurd h2 (by omega)
        · omega
    rcases hp3 with rfl | rfl
    · norm_num at hdv
      omega
    · norm_num at hdv
      omega
  calc (max L 1 : ℕ) = (max L 1 : ℕ) := rfl
    _ < 1 * ((Finset.range (max L 1)).filter (fun n =>
        18 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ^ 2 ≤ n)).card := by
        rw [one_mul]
        exact lt_of_lt_of_le (by omega) h
