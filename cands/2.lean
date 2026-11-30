import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q = 3 mod 8, the quotient (4^q+1)/5 is an integer. -/
private theorem five_dvd_four_pow_add_one {q : ℕ} (hq : q % 8 = 3) :
    5 ∣ (4 : ℕ) ^ q + 1 := by
  have hq4 : q % 4 = 3 := by omega
  obtain ⟨t, ht⟩ : ∃ t, q = 4 * t + 3 := ⟨q / 4, by omega⟩
  rw [ht]
  have : (4 : ℕ) ^ (4 * t + 3) = (4^4)^t * 4^3 := by rw [pow_add, pow_mul]
  rw [this]
  have h1 : (4^4 : ℕ) % 5 = 1 := by norm_num
  have h2 : (4^3 : ℕ) % 5 = 4 := by norm_num
  omega

/-- For q = 3 mod 8, (4^q+1)/5 is congruent to 2 mod 3. -/
private theorem quotient_mod_three {q : ℕ} (hq : q % 8 = 3) :
    (((4 : ℕ) ^ q + 1) / 5) % 3 = 2 := by
  have h5 := five_dvd_four_pow_add_one hq
  have hmod3 : ((4 : ℕ) ^ q + 1) % 3 = 2 := by
    have h : (4 : ℕ) ^ q % 3 = 1 := by
      have hp : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have := hp.pow q
      rw [Nat.ModEq] at this
      simpa using this
    omega
  obtain ⟨t, ht⟩ := h5
  rw [← ht] at hmod3 ⊢
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (((4 : ℕ) ^ q + 1) / 5), ?_, ?_⟩
  · have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
    rw [show (2 : ℕ) ^ (2 * q ^ 1) = (4 : ℕ) ^ q by
      rw [pow_one, show 2 * q = 2 * q from rfl, pow_mul]; ring]
    exact h
  · rw [pow_one, show 2 * q = 2 * q from rfl, pow_mul]
    exact dvd_rfl
