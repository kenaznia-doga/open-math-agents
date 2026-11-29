import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := ∀ q : ℕ, q.Prime → 1200 < q → q%8=1 →
--   ∃ k x : ℕ, x%3=2 ∧ x ∣ (2^(2*q^k)+1)/5

-- For q odd, 4^q ≡ 4 (mod 10), hence 10 ∣ 4^q + 1, hence 2 ∣ (4^q+1)/5.
-- Take k = 1, x = 2.

private lemma four_pow_mod_ten (q : ℕ) (hq : q % 2 = 1) : 4 ^ q % 10 = 4 := by
  induction q using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · omega
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · interval_cases n
      · omega
      · norm_num
    · have hn2 : n - 2 < n := by omega
      have hodd2 : (n - 2) % 2 = 1 := by omega
      have ih2 := ih (n - 2) hn2 hodd2
      have heq : 4 ^ n = 4 ^ (n - 2) * 4 ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [heq]
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hqbig hqmod
  refine ⟨1, 2, by decide, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hpow : 2 ^ (2 * q ^ 1) = 4 ^ q := by
    rw [pow_one, ← pow_mul]
    norm_num
  rw [hpow]
  have hmod : 4 ^ q % 10 = 4 := four_pow_mod_ten q hqodd
  have h10 : 10 ∣ 4 ^ q + 1 := by omega
  have h2 : 2 ∣ 4 ^ q + 1 := by
    obtain ⟨c, hc⟩ := h10
    exact ⟨5 * c, by omega⟩
  obtain ⟨t, ht⟩ := h2
  have h5 : 5 ∣ 4 ^ q + 1 := by
    obtain ⟨c, hc⟩ := h10
    exact ⟨2 * c, by omega⟩
  obtain ⟨s, hs⟩ := h5
  have hdiv : (4 ^ q + 1) / 5 = s := by omega
  rw [hdiv]
  exact ⟨t, by omega⟩
