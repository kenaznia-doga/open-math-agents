import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.Helpers

lemma fork_gap_bound {k x y P v : ℕ} (hk : 0 < k)
    (hp : P = x*y) (hv : v = k*((1+x)*(1+y))) :
    P ≤ x*(v/k-P) := by
  rw [hv, Nat.mul_div_cancel_left _ hk, hp]
  have h : (1+x)*(1+y) = x*y+(1+x+y) := by ring
  rw [h, Nat.add_sub_cancel_left]
  nlinarith

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro c hc hpow
  refine ⟨1, ?_⟩
  intro a T
  dsimp only
  intro ha hn hndiv hcop hstruct
  obtain ⟨hxy, hxn, hyn, hxT, hyT, hnT, hP, hv, hW⟩ := hstruct
  obtain ⟨hcard, hsub, hprime⟩ := hW
  have hk : 0 < (n+1).gcd v := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)
  have hgap := OMA.Helpers.fork_gap_bound (k := (n+1).gcd v) (x := P.minFac)
    (y := P / P.minFac) (P := P) (v := v) hk hP hv
  have hmin : P.minFac ≤ P := Nat.minFac_le (by
    rintro rfl
    exact hn.ne_zero (by simp))
  calc P ≤ P.minFac * (v / (n+1).gcd v - P) := hgap
    _ ≤ 1 * (v / (n+1).gcd v - P) := by
        by_cases h : v / (n+1).gcd v - P = 0
        · rw [h, mul_zero]; exact Nat.zero_le _
        · exact Nat.mul_le_mul_right _ hmin
    _ = 1 * (v / (n+1).gcd v - P) := rfl
