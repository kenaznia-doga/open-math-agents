import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hqbig hq1
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · have hqodd : q % 2 = 1 := by omega
    have h5dvd : 5 ∣ 2 ^ (2 * q) + 1 := by
      have h4 : 2 ^ (2 * q) = 4 ^ q := by
        rw [show 2 * q = 2 * q from rfl, pow_mul]
      rw [h4]
      have hodd : 4 ^ q % 5 = 4 := by
        induction q with
        | zero => omega
        | succ n ih =>
          rw [pow_succ, Nat.mul_mod]
          rcases Nat.even_or_odd n with he | ho
          · have h1 : (4 : ℕ) ^ n % 5 = 1 := by
              obtain ⟨m, rfl⟩ := he
              rw [pow_mul, show (4:ℕ)^2 = 16 by norm_num,
                show (16:ℕ) % 5 = 1 by norm_num, Nat.pow_mod, one_pow, Nat.one_mod]
            rw [h1]; norm_num
          · have h4' : (4 : ℕ) ^ n % 5 = 4 := ih ho
            rw [h4']; norm_num
      rw [hodd]; norm_num
    obtain ⟨c, hc⟩ := h5dvd
    have hcval : (2 ^ (2 * q) + 1) / 5 = c := by
      rw [hc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
    rw [hcval]
    have hmod : 2 ^ (2 * q) % 3 = 1 := by
      have h4 : 2 ^ (2 * q) = 4 ^ q := by
        rw [show 2 * q = 2 * q from rfl, pow_mul]
      rw [h4, Nat.pow_mod, show (4:ℕ) % 3 = 1 by norm_num, one_pow, Nat.one_mod]
    have h5c : 5 * c = 2 ^ (2 * q) + 1 := hc
    have hres : 5 * c % 3 = 2 := by
      rw [h5c, Nat.add_mod, hmod]; norm_num
    have : c % 3 = 1 := by omega
    omega
  · exact Nat.div_dvd_of_dvd h5dvd
