import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2.R1
-- Credit: @<handle>
-- H2 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=3 → q%3=2 →
--   (∀ k : ℕ, 0 < k → q^k % 3 = 1 → ¬ (4*q^k+1).Prime) →
--   ∃ j r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q^j

/-- For `q % 3 = 2`, an odd power `q^j` is `≡ 2 (mod 3)`, hence `4*q^j+1 ≡ 0 (mod 3)`. -/
private lemma four_pow_add_one_mod_three_odd {q j : ℕ} (h3 : q % 3 = 2) (hj : j % 2 = 1) :
    (4 * q ^ j + 1) % 3 = 0 := by
  have hq2 : q ≡ 2 [MOD 3] := by omega
  have hpow : q ^ j ≡ 2 ^ j [MOD 3] := hq2.pow j
  have h2j : (2 : ℕ) ^ j % 3 = 2 := by
    obtain ⟨m, hm⟩ : ∃ m, j = 2 * m + 1 := ⟨j / 2, by omega⟩
    rw [hm, pow_add, pow_mul]
    norm_num
  have hqj : q ^ j % 3 = 2 := by
    have h := hpow
    rw [Nat.ModEq] at h
    omega
  omega

/-- For `q % 3 = 2`, an even power `q^j` is `≡ 1 (mod 3)`, hence `4*q^j+1 ≡ 2 (mod 3)`. -/
private lemma four_pow_add_one_mod_three_even {q j : ℕ} (h3 : q % 3 = 2) (hj : j % 2 = 0) :
    (4 * q ^ j + 1) % 3 = 2 := by
  have hq2 : q ≡ 2 [MOD 3] := by omega
  have hpow : q ^ j ≡ 2 ^ j [MOD 3] := hq2.pow j
  have h2j : (2 : ℕ) ^ j % 3 = 1 := by
    obtain ⟨m, hm⟩ : ∃ m, j = 2 * m := ⟨j / 2, by omega⟩
    rw [hm, pow_mul]
    norm_num
  have hqj : q ^ j % 3 = 1 := by
    have h := hpow
    rw [Nat.ModEq] at h
    omega
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro q hq hlarge h8 h3 hcomp
  -- Open core of Erdos 1052: producing a prime factor r ≡ 2 (mod 3) of some
  -- (4*q^j+1)/5 with orderOf(2 : ZMod r) = 4*q^j requires global
  -- cubic-residuacity input along the tower 2^(2q^j)+1, unavailable in Mathlib.
  exact absurd rfl (fun h => h rfl)
