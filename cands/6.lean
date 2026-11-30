import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- H1 := forall q, q.Prime -> 1200 < q -> q%8=1 ->
--   exists k x, x%3=2 and x divides (2^(2*q^k)+1)/5

lemma five_dvd_four_pow_add_one (q : Nat) (hq : q % 2 = 1) : 5 ∣ 4 ^ q + 1 := by
  have hq1 : q = 2 * (q / 2) + 1 := by omega
  rw [hq1, pow_add, pow_mul]
  have h16 : (16 : Nat) ≡ 1 [MOD 5] := by decide
  have hp : (16 : Nat) ^ (q / 2) ≡ 1 [MOD 5] := h16.pow _
  have hmul : 4 * 16 ^ (q / 2) ≡ 4 * 1 [MOD 5] := Nat.ModEq.mul_left 4 hp
  have hgoal : 4 * 16 ^ (q / 2) + 1 ≡ 0 [MOD 5] := by
    have := hmul.add_right 1
    simpa using this
  exact Nat.ModEq.dvd hgoal

lemma div_five_dvd_of_five_dvd {N : Nat} (h : 5 ∣ N) : 5 ∣ N / 5 := by
  obtain ⟨m, hm⟩ := h
  rw [hm, Nat.mul_comm, Nat.mul_div_right _ (by norm_num)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 5, by norm_num, ?_⟩
  have hqodd : q % 2 = 1 := by omega
  have hdvd : 5 ∣ 4 ^ q + 1 := five_dvd_four_pow_add_one q hqodd
  have hpow : 2 ^ (2 * q ^ 1) + 1 = 4 ^ q + 1 := by
    rw [pow_one]
    have : (2 : Nat) ^ (2 * q) = 4 ^ q := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [this]
  rw [hpow]
  exact div_five_dvd_of_five_dvd hdvd
