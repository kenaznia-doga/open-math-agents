import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R1.H2 := by
  intro c hc hfac
  refine ⟨0, ?_⟩
  intro a S b u ha hcard hsub hprime heq
  have hle : (∑ p ∈ S.filter (fun p => 3 ≤ cardFactors (ordCompl[2] (1 + p))),
        ((S.filter (fun r => r ∣ 1 + p)).card - 1)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro p hp
    simp only [Finset.mem_filter] at hp
    have h1 : (S.filter (fun r => r ∣ 1 + p)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      by_contra hxy
      have hxS : x ∈ S := hx.1
      have hyS : y ∈ S := hy.1
      have hxp : x.Prime := (hprime x hxS).1
      have hyp : y.Prime := (hprime y hyS).1
      have hxd : x ∣ 1 + p := hx.2
      have hyd : y ∣ 1 + p := hy.2
      have hxy' : x * y ∣ 1 + p := hxp.prime.coprime_iff_not_dvd.mpr (by
        intro h
        exact hxy ((Nat.prime_dvd_prime_iff_eq hxp hyp).mp h)) |>.mul_dvd_of_dvd_of_dvd hxd hyd
      have hx2 : 2 ≤ x := hxp.two_le
      have hy2 : 2 ≤ y := hyp.two_le
      have h4 : 4 ≤ x * y := by nlinarith
      have hlt : x * y ≤ 1 + p := Nat.le_of_dvd (by positivity) hxy'
      have hp3 : 3 ≤ p := by
        have := hsub hxS
        simp only [Finset.mem_Icc] at this
        omega
      have hpd : p ∣ 1 + p := by omega
      have hpx : p ∣ x * y := dvd_trans hpd hxy'
      rcases hxp.prime.dvd_mul.mp hpx with h | h
      · have := Nat.le_of_dvd (by positivity) h
        omega
      · have := Nat.le_of_dvd (by positivity) h
        omega
    omega
  omega
