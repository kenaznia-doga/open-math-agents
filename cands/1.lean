import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

lemma pow_mod_five (n : Nat) : 2^(4*n) % 5 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    rw [Nat.mul_mod, ih]
    norm_num

lemma pow_mod_three (n : Nat) : 2^(2*n) % 3 = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add]
    rw [Nat.mul_mod, ih]
    norm_num

lemma aurifeuillean (q : Nat) (hq : q % 2 = 1) :
    (2^q - 2^((q+1)/2) + 1) * (2^q + 2^((q+1)/2) + 1) = 2^(2*q) + 1 := by
  have h2 : 2^((q+1)/2) * 2^((q+1)/2) = 2^(q+1) := by
    rw [← pow_add]
    congr 1
    omega
  have hle : 2^((q+1)/2) ≤ 2^q := by
    apply Nat.pow_le_pow_right (by norm_num)
    omega
  have hsub : 2^q - 2^((q+1)/2) + 1 = 2^q + 1 - 2^((q+1)/2) := by omega
  rw [hsub]
  have hle2 : 2^((q+1)/2) ≤ 2^q + 1 := by omega
  rw [Nat.sub_mul, Nat.add_mul]
  rw [Nat.sub_add_cancel hle2]
  have hsq : 2^q * 2^q = 2^(2*q) := by rw [← pow_add]; ring_nf
  have hq1 : 2^q * 2 = 2^(q+1) := by rw [← pow_succ]; ring_nf
  have key : 2^q * 2^q + 1 * 2^q + 1 * 2^q + 1 * 1 - 2^((q+1)/2) * 2^((q+1)/2) = 2^(2*q) + 1 := by
    rw [h2, hsq]
    have : 2^q + 2^q = 2^(q+1) := by omega
    omega
  linarith [key]

lemma five_dvd_second (q : Nat) (hq : q % 8 = 1) :
    5 ∣ 2^q + 2^((q+1)/2) + 1 := by
  have hq4 : q % 4 = 1 := by omega
  have hs4 : (q+1)/2 % 4 = 1 := by omega
  have h1 : 2^q % 5 = 2 := by
    have hqeq : q = 4*(q/4) + q%4 := by omega
    conv => lhs; rw [hqeq]
    rw [pow_add, Nat.mul_mod, pow_mod_five, hq4]
    norm_num
  have h2 : 2^((q+1)/2) % 5 = 2 := by
    have hseq : (q+1)/2 = 4*((q+1)/2/4) + (q+1)/2%4 := by omega
    conv => lhs; rw [hseq]
    rw [pow_add, Nat.mul_mod, pow_mod_five, hs4]
    norm_num
  omega

lemma three_mod_second (q : Nat) (hq : q % 2 = 1) :
    2^((q+1)/2) % 3 = 2 := by
  have hodd : (q+1)/2 % 2 = 1 := by omega
  have hseq : (q+1)/2 = 2*((q+1)/2/2) + (q+1)/2%2 := by omega
  conv => lhs; rw [hseq]
  rw [pow_add, Nat.mul_mod, pow_mod_three, hodd]
  norm_num

lemma three_mod_first (q : Nat) (hq : q % 2 = 1) :
    2^q % 3 = 2 := by
  have hqeq : q = 2*(q/2) + q%2 := by omega
  conv => lhs; rw [hqeq]
  rw [pow_add, Nat.mul_mod, pow_mod_three, hq]
  norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hqprime hqbig hqmod
  refine ⟨1, 2^q + 2^((q+1)/2) + 1, ?_, ?_⟩
  · have hqodd : q % 2 = 1 := by omega
    have h1 := three_mod_first q hqodd
    have h2 := three_mod_second q hqodd
    omega
  · have hqodd : q % 2 = 1 := by omega
    have hfac := aurifeuillean q hqodd
    have h5 := five_dvd_second q hqmod
    have hpow : 2^(2*q^1) = 2^(2*q) := by rw [pow_one]
    rw [hpow]
    have hLdvd : (2^q + 2^((q+1)/2) + 1) ∣ 2^(2*q) + 1 := by
      rw [← hfac]
      exact dvd_mul_left _ _
    obtain ⟨c, hc⟩ := hLdvd
    obtain ⟨d, hd⟩ := h5
    have hN : 2^(2*q) + 1 = 5 * (c * d) := by
      rw [hc, hd]; ring
    rw [hN]
    refine ⟨c * d, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 5)]
