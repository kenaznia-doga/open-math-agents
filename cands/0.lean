import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H2_R1

set_option maxHeartbeats 1000000 in
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H2.R1.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H2_R1.H1 := by
  intro k
  refine ⟨1, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hthick h2card h44 hge hw h1024 t z hk ht he hz hz3 hzf hzd p hp hpt hpF hresid D hD hD1 hnD horder
  show (∏ q ∈ D.primeFactors ∩ S, q) ≤ 1
  apply Finset.prod_le_one
  · intro q _
    exact Nat.zero_le q
  · intro q hq
    obtain ⟨hqD, hqS⟩ := Finset.mem_inter.mp hq
    have hqpr := Nat.prime_of_mem_primeFactors hqD
    have hqd : q ∣ D := Nat.dvd_of_mem_primeFactors hqD
    have hqn : q ∣ n := hqd.trans hnD
    have hqp : p ∣ q - 1 := (horder q hqD).2
    have hq2 : q ≠ 2 := by
      rintro rfl
      have := Nat.le_of_dvd (by omega : 0 < 2 - 1) hqp
      omega
    have hsq : q ∈ S := (hS q).mpr ⟨hqpr, hq2, (hqpr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by
      have := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpr.pos)
      omega)⟩
    have hge2626 : 2626 ≤ q := hge q hsq
    omega
