import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  refine ⟨1, 2^q - 2^((q+1)/2) + 1, ?_, ?_⟩
  · -- x ≡ 2 mod 3
    have hqodd : q % 2 = 1 := by omega
    have hq4 : q % 4 = 1 := by omega
    have h2q : 2^q % 3 = 2 := by
      obtain ⟨t, ht⟩ : ∃ t, q = 2*t + 1 := ⟨q/2, by omega⟩
      rw [ht, pow_add, pow_mul]
      have h4 : (2^2)^t % 3 = 1 := by
        have h : 2^2 % 3 = 1 := by decide
        induction t with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.mul_mod, ih, h]
          decide
      rw [Nat.mul_mod, h4]
      decide
    have h2h : 2^((q+1)/2) % 3 = 2 := by
      obtain ⟨t, ht⟩ : ∃ t, (q+1)/2 = 2*t + 1 := ⟨((q+1)/2 - 1)/2, by omega⟩
      rw [ht, pow_add, pow_mul]
      have h4 : (2^2)^t % 3 = 1 := by
        have h : 2^2 % 3 = 1 := by decide
        induction t with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Nat.mul_mod, ih, h]
          decide
      rw [Nat.mul_mod, h4]
      decide
    have hle : 2^((q+1)/2) ≤ 2^q := by
      apply Nat.pow_le_pow_right <;> omega
    obtain ⟨a, ha⟩ : ∃ a, 2^q = 3*a + 2 := ⟨(2^q - 2)/3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, 2^((q+1)/2) = 3*b + 2 := ⟨(2^((q+1)/2) - 2)/3, by omega⟩
    have hba : b ≤ a := by
      have : 3*b + 2 ≤ 3*a + 2 := by rw [← hb, ← ha]; exact hle
      omega
    rw [ha, hb]
    have heq : 3*a + 2 - (3*b + 2) = 3*(a-b) := by omega
    rw [heq]
    omega
  · -- x ∣ (4^q+1)/5
    have hq4 : q % 4 = 1 := by omega
    have hprod : (2^q + 2^((q+1)/2) + 1) * (2^q - 2^((q+1)/2) + 1) = 4^q + 1 := by
      have hle : 2^((q+1)/2) ≤ 2^q := by
        apply Nat.pow_le_pow_right <;> omega
      have h4q : 4^q = 2^(2*q) := by rw [show (4:ℕ) = 2^2 from rfl, ← pow_mul]
      rw [h4q, show 2*q = q + q from by ring, pow_add]
      have hsq : 2^q * 2^q = (2^q)^2 := by ring
      rw [hsq]
      have hsq2 : 2^((q+1)/2) * 2^((q+1)/2) = (2^((q+1)/2))^2 := by ring
      -- (A+B+1)(A-B+1) = (A+1)^2 - B^2 = A^2 + 2A + 1 - B^2
      -- A = 2^q, B = 2^((q+1)/2), A^2 = 2^(2q), B^2 = 2^(q+1) = 2*A
      have hB2 : (2^((q+1)/2))^2 = 2 * 2^q := by
        rw [show (2^((q+1)/2))^2 = 2^(2*((q+1)/2)) from by rw [pow_mul]; ring_nf]
        congr 1
        omega
      nlinarith [hle, sq_nonneg (2^q : ℤ), Nat.pow_nonneg (by norm_num : (0:ℕ) ≤ 2) q,
        Nat.pow_nonneg (by norm_num : (0:ℕ) ≤ 2) ((q+1)/2)]
    have h5 : 5 ∣ 2^q + 2^((q+1)/2) + 1 := by
      have h2q : 2^q % 5 = 2 := by
        obtain ⟨t, ht⟩ : ∃ t, q = 4*t + 1 := ⟨q/4, by omega⟩
        rw [ht, pow_add, pow_mul]
        have h16 : (2^4)^t % 5 = 1 := by
          have h : 2^4 % 5 = 1 := by decide
          induction t with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Nat.mul_mod, ih, h]
            decide
        rw [Nat.mul_mod, h16]
        decide
      have h2h : 2^((q+1)/2) % 5 = 3 := by
        obtain ⟨t, ht⟩ : ∃ t, q = 4*t + 1 := ⟨q/4, by omega⟩
        have hhalf : (q+1)/2 = 2*t + 1 := by omega
        rw [hhalf, pow_add, pow_mul]
        have ht_even : t % 2 = 0 := by omega
        obtain ⟨u, hu⟩ : ∃ u, t = 2*u := ⟨t/2, by omega⟩
        rw [hu, pow_mul]
        have h4 : ((2^2)^2)^u % 5 = 1 := by
          have h : (2^2)^2 % 5 = 1 := by decide
          induction u with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, Nat.mul_mod, ih, h]
            decide
        rw [Nat.mul_mod, h4]
        decide
      have hle : 2^((q+1)/2) ≤ 2^q := by
        apply Nat.pow_le_pow_right <;> omega
      obtain ⟨a, ha⟩ : ∃ a, 2^q = 5*a + 2 := ⟨(2^q - 2)/5, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, 2^((q+1)/2) = 5*b + 3 := ⟨(2^((q+1)/2) - 3)/5, by omega⟩
      refine ⟨a + b, ?_⟩
      rw [ha, hb]
      ring
    have h5x : 5 * (2^q - 2^((q+1)/2) + 1) ∣ 4^q + 1 := by
      rw [← hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_right 5 _) _
    obtain ⟨k, hk⟩ := h5x
    have hdiv : (4^q + 1) / 5 = (2^q - 2^((q+1)/2) + 1) * k := by
      rw [hk, Nat.mul_comm 5, Nat.mul_assoc, Nat.mul_comm 5, Nat.mul_right_comm,
        Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
    rw [show 2^(2*q^1) = 4^q from by
      rw [pow_one, show (4:ℕ) = 2^2 from rfl, ← pow_mul]; ring_nf]
    rw [hdiv]
    exact dvd_mul_right _ _
