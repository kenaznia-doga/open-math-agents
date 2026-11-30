import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1

/-- For a prime q congruent to 1 mod 8, 5 divides 2^(2q)+1. -/
private theorem five_dvd (q : ℕ) (hq : q.Prime) (h8 : q % 8 = 1) :
    5 ∣ 2^(2*q)+1 := by
  have hodd : q % 2 = 1 := by omega
  have he : 2^(2*q) = 4^q := by rw [pow_mul]; norm_num
  rw [he]
  have hpow : (4:ℕ)^q % 5 = 4 := by
    have hneg : (4:ℕ) ≡ 5 - 1 [MOD 5] := by decide
    have h2 : (4:ℕ)^q ≡ (5-1)^q [MOD 5] := hneg.pow q
    have h3 : ((5:ℕ)-1)^q ≡ 4 [MOD 5] := by
      have h4q : (4:ℕ)^q % 5 = 4 := by
        induction q using Nat.strong_induction_on with
        | h q ih =>
          rcases Nat.eq_zero_or_pos q with h0 | hpos
          · omega
          · rcases Nat.lt_or_ge q 2 with h1 | hge
            · omega
            · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 2 := ⟨q - 2, by omega⟩
              rw [pow_add]
              have hm : (4:ℕ)^q' * 4^2 % 5 = (4^q' % 5) * (16 % 5) % 5 := by
                rw [Nat.mul_mod, Nat.mul_mod]
              rw [hm]
              have hq'odd : q' % 2 = 1 := by omega
              have := ih q' (by omega) (by omega)
              rw [this]
              norm_num
      exact h4q
    calc (4:ℕ)^q ≡ (5-1)^q [MOD 5] := h2
      _ ≡ 4 [MOD 5] := h3
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hgt h8
  exact ⟨1, (2^(2*q)+1)/5, by
    have h5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1.five_dvd q hq h8
    have hmod : (2^(2*q)+1) % 3 = 2 := by
      have he : 2^(2*q) = 4^q := by rw [pow_mul]; norm_num
      rw [he]
      have : (4:ℕ)^q % 3 = 1 := by
        have h4 : (4:ℕ) % 3 = 1 := by norm_num
        rw [Nat.pow_mod]
        rw [h4]
        simp
      omega
    have h5mod : 5 % 3 = 2 := by norm_num
    have hdiv : (2^(2*q)+1)/5 * 5 = 2^(2*q)+1 := Nat.div_mul_cancel h5
    have : ((2^(2*q)+1)/5 * 5) % 3 = 2 := by rw [hdiv]; exact hmod
    rw [Nat.mul_mod] at this
    omega, Nat.div_dvd_of_dvd h5⟩
