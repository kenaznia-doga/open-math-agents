import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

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
  intro c _hc _hpow
  refine ⟨1, ?_⟩
  intro a T
  dsimp only
  intro _ha _hn _hnd _hcop hfork
  obtain ⟨_hxy, _hxn, _hyn, _hxT, _hyT, _hnT, hP, hv, _hW⟩ := hfork
  have hk : 0 < (n+1).gcd v := by
    by_contra h
    have h0 : (n+1).gcd v = 0 := Nat.eq_zero_of_not_pos h
    have h1 : n+1 = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
    have := _hn
    omega
  have := OMA.Helpers.fork_gap_bound (k := (n+1).gcd v) (x := (n+1)/((n+1).gcd v)).minFac
    (y := (n+1)/((n+1).gcd v) / ((n+1)/((n+1).gcd v)).minFac)
    (P := (n+1)/((n+1).gcd v)) (v := v) hk hP hv
  exact this
