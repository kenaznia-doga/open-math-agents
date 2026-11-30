import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2, by norm_num, ?_⟩
  have hqodd : Odd q := by
    rw [Nat.odd_iff]
    omega
  have hcop : q.Coprime 2 := Nat.coprime_two_right.mpr hqodd
  have hdvd : q ∣ 2 ^ (2 * q ^ 1) + 1 := by
    have h := hcop.symm.nat_add_dvd_pow_add_pow (2 ^ (2 * q ^ 1)) 1
    rw [one_pow, ← pow_mul] at h
    have he : 2 * q ^ 1 * 2 = 2 * (2 * q ^ 1) := by ring
    rw [he] at h
    exact h
  have h5 : ¬ 5 ∣ 2 ^ (2 * q ^ 1) + 1 := by
    intro h
    have hmod : 2 ^ (2 * q ^ 1) + 1 ≡ 0 [MOD 5] := h
    have hq5 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    have h2 : 2 ^ (2 * q ^ 1) ≡ 1 [MOD 5] := by
      rcases hq5 with h | h
      · have he : 2 * q ^ 1 = 4 * (q ^ 1 / 2) + 2 := by omega
        rw [he, pow_add, pow_mul]
        have h1 : (2 ^ 4) ^ (q ^ 1 / 2) ≡ 1 [MOD 5] := by
          have : (2 ^ 4 : ℕ) = 16 := by norm_num
          rw [this]
          exact Nat.ModEq.pow _ (by decide)
        calc 2 ^ 4 ^ (q ^ 1 / 2) * 2 ^ 2 ≡ 1 * 4 [MOD 5] := h1.mul_right _
          _ = 4 := by norm_num
      · have he : 2 * q ^ 1 = 4 * (q ^ 1 / 2) + 6 := by omega
        rw [he, pow_add, pow_mul]
        have h1 : (2 ^ 4) ^ (q ^ 1 / 2) ≡ 1 [MOD 5] := by
          have : (2 ^ 4 : ℕ) = 16 := by norm_num
          rw [this]
          exact Nat.ModEq.pow _ (by decide)
        calc 2 ^ 4 ^ (q ^ 1 / 2) * 2 ^ 6 ≡ 1 * 64 [MOD 5] := h1.mul_right _
          _ = 64 := by norm_num
          _ ≡ 4 [MOD 5] := by decide
    have h3 : 2 ^ (2 * q ^ 1) + 1 ≡ 4 + 1 [MOD 5] := h2.add_right 1
    rw [hmod] at h3
    omega
  have hdvd2 : 2 ∣ 2 ^ (2 * q ^ 1) + 1 := by
    have hpos : 0 < 2 * q ^ 1 := by
      have := hq.pos
      positivity
    have h2 : 2 ^ (2 * q ^ 1) = 2 * 2 ^ (2 * q ^ 1 - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2]
    omega
  obtain ⟨m, hm⟩ := hdvd2
  have h5m : ¬ 5 ∣ m := by
    intro h
    apply h5
    rw [hm]
    exact dvd_mul_of_dvd_right h 2
  have hqm : q ∣ m := by
    have h := hdvd
    rw [hm] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h' | h'
    · exact h'
    · omega
  have h5dvd : 5 ∣ 2 ^ (2 * q ^ 1) + 1 := by
    by_contra h
    exact h5 h
  obtain ⟨k, hk⟩ := h5dvd
  have h2m : 2 ∣ m := by
    have hprod : 2 * m = 5 * k := by rw [hm, hk]
    have hq5 : ¬ 5 ∣ q := by
      intro h
      have := hq.dvd_of_dvd_pow h
      omega
    have h2k : 2 ∣ k := by
      have h2' : 2 ∣ 5 * k := by rw [← hprod]; exact dvd_mul_right 2 m
      exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2' |>.resolve_left (by decide)
    obtain ⟨k', hk'⟩ := h2k
    refine ⟨k', ?_⟩
    rw [hk'] at hprod
    omega
  exact ⟨h2m, hqm⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2
