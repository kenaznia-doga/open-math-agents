import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 →   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

private theorem pow_two_mod_three_of_even {n : ℕ} (hn : 2 ∣ n) :
    2 ^ n % 3 = 1 := by
  obtain ⟨t, rfl⟩ := hn
  rw [mul_comm, pow_mul]
  have h4 : (4 : ℕ) % 3 = 1 := by norm_num
  have : 4 ^ t % 3 = 1 := by
    have h := h4
    induction t with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h4]; norm_num
  exact this

private theorem five_dvd_four_pow_add_one {q : ℕ} (hq : q % 4 = 1) :
    5 ∣ 4 ^ q + 1 := by
  have key : ∀ m : ℕ, 4 ^ (4 * m + 1) % 5 = 4 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by ring
      rw [this, pow_add, Nat.mul_mod, ih]
      norm_num
  obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 1 := ⟨q / 4, by omega⟩
  rw [hm]
  have := key m
  omega

private theorem four_pow_add_one_mod_three {q : ℕ} (hq : q % 2 = 1) :
    (4 ^ q + 1) % 3 = 2 := by
  have key : ∀ m : ℕ, 4 ^ (2 * m + 1) % 3 = 1 := by
    intro m
    induction m with
    | zero => norm_num
    | succ k ih =>
      have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      rw [this, pow_add, Nat.mul_mod, ih]
      norm_num
  obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
  rw [hm]
  have := key m
  omega

private theorem quotient_mod_three {q : ℕ} (hq8 : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq1 : q % 2 = 1 := by omega
  have hq4 : q % 4 = 3 := by omega
  have hq41 : q % 4 = 3 := hq4
  have heq : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [heq]
  have h5 : 5 ∣ 4 ^ q + 1 := by
    have key : ∀ m : ℕ, 4 ^ (4 * m + 3) % 5 = 4 := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        have : 4 * (k + 1) + 3 = (4 * k + 3) + 4 := by ring
        rw [this, pow_add, Nat.mul_mod, ih]
        norm_num
    obtain ⟨m, hm⟩ : ∃ m, q = 4 * m + 3 := ⟨q / 4, by omega⟩
    rw [hm]
    have := key m
    omega
  have hmod3 : (4 ^ q + 1) % 3 = 2 := four_pow_add_one_mod_three hq1
  obtain ⟨t, ht⟩ := h5
  have : 5 * t % 3 = 2 := by rw [← ht]; exact hmod3
  have : t % 3 = 1 := by omega
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
