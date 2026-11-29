import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.Helpers1052

lemma gap_bound {k x y P v : ℕ} (hk : 0 < k)
    (hp : P = x*y) (hv : v = k*((1+x)*(1+y))) :
    P ≤ x*(v/k-P) := by
  rw [hv, Nat.mul_div_cancel_left _ hk, hp]
  have h : (1+x)*(1+y) = x*y+(1+x+y) := by ring
  rw [h, Nat.add_sub_cancel_left]
  nlinarith

end OMA.Helpers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro c hc hpow
  refine ⟨1, ?_⟩
  intro a T b u m A B n v k P ha hn hnd hcop hstruct
  dsimp only at hstruct ⊢
  obtain ⟨-, -, -, -, -, -, hP, hv, -⟩ := hstruct
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [h] at hv
      simp at hv
      have : (1 + P.minFac) * (1 + P / P.minFac) = 0 := by omega
      nlinarith [Nat.zero_le P.minFac, Nat.zero_le (P / P.minFac)]
    · exact h
  have h := OMA.Helpers1052.gap_bound hk hP hv
  calc P ≤ P.minFac * (v / k - P) := h
    _ = 1 * (v / k - P) := by rw [hP]
    _ = 1 * (v / k - P) := rfl
