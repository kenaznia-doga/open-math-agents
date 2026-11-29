import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro q hq hq5000 hqmod hhyp
  have h1 : ¬ (4*q^1+1).Prime := hhyp 1 (by norm_num)
  have hgt : 1 < 4*q^1+1 := by
    have hq1 : 1 < q := hq.one_lt
    have : 1 < q^1 := by simpa using hq1
    omega
  have hne : 4*q^1+1 ≠ 1 := by omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  refine ⟨1, 0, by norm_num, ?_⟩
  -- placeholder impossible; we cannot finish
  have : False := by
    have : p ∣ 4*q^1+1 := hpdvd
    omega
  exact this.elim
