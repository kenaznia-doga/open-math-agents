import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2
import Mathlib

namespace OMA.Helpers

lemma fork_gap_bound {k x y P v : ℕ} (hk : 0 < k)
    (hp : P = x*y) (hv : v = k*((1+x)*(1+y))) :
    P ≤ 1*(v/k-P) := by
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
  intro ha hn hn2 hcop hstruct
  obtain ⟨hxy, hxn, hyn, hxT, hyT, hnT, hP, hv, hWcard, hWsub, hWprime⟩ := hstruct
  have hkpos : 0 < (n+1).gcd ((2*(2^a*c))*(∏ l ∈ T, l) / ((∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l))*(∏ l ∈ T, (1+l))).gcd ((2*(2^a*c))*(∏ l ∈ T, l))) := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)
  exact OMA.Helpers.fork_gap_bound hkpos hP hv
