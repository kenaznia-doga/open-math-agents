import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- Credit: @<handle>
-- H2 := forall q : Nat, q.Prime -> 1200 < q -> q%8=3 ->
--   exists k x : Nat, x%3=2 /\ x | (2^(2*q^k)+1)/5

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

/-- For q congruent to 3 mod 8, 4^q + 1 is congruent to 2 mod 3. -/
private theorem four_pow_mod_three {q : Nat} (hq : q % 8 = 3) :
    (2 ^ (2 * q) + 1) % 3 = 2 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hmod : (4 : Nat) ≡ 1 [MOD 3] := by decide
  have hp : 4 ^ q ≡ 1 ^ q [MOD 3] := hmod.pow q
  rw [Nat.ModEq] at hp
  simp only [one_pow] at hp
  have h1 : 4 ^ q % 3 = 1 := hp
  omega

/-- 5 divides 4^q + 1 when q is odd. -/
private theorem five_dvd {q : Nat} (hq : q % 2 = 1) : 5 ∣ 2 ^ (2 * q) + 1 := by
  have h4 : 2 ^ (2 * q) = 4 ^ q := by rw [pow_mul]
  rw [h4]
  have hmod : (4 : Nat) ≡ 4 [MOD 5] := by decide
  have hp : 4 ^ q ≡ 4 ^ q [MOD 5] := Nat.ModEq.refl _
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with h | h
  · have : 4 ^ q % 5 = 4 := by
      have hq' : q = 4 * (q / 4) + 1 := by omega
      conv => lhs; rw [hq']
      rw [pow_add, pow_mul]
      have h16 : (4 : Nat) ^ 4 % 5 = 1 := by decide
      have : (4 : Nat) ^ 4 ≡ 1 [MOD 5] := by decide
      have hh := this.pow (q / 4)
      rw [Nat.ModEq] at hh
      simp only [one_pow] at hh
      rw [show (4:Nat)^(4*(q/4)) = ((4:Nat)^4)^(q/4) by rw [pow_mul]]
      rw [hh]
      simp
    omega
  · have : 4 ^ q % 5 = 4 := by
      have hq' : q = 4 * (q / 4) + 3 := by omega
      conv => lhs; rw [hq']
      rw [pow_add, pow_mul]
      have : (4 : Nat) ^ 4 ≡ 1 [MOD 5] := by decide
      have hh := this.pow (q / 4)
      rw [Nat.ModEq] at hh
      simp only [one_pow] at hh
      rw [show (4:Nat)^(4*(q/4)) = ((4:Nat)^4)^(q/4) by rw [pow_mul]]
      rw [hh]
      simp
      decide
    omega

/-- The quotient (4^q+1)/5 is congruent to 2 mod 3 when q is 3 mod 8. -/
private theorem quotient_mod_three {q : Nat} (hq : q % 8 = 3) :
    ((2 ^ (2 * q) + 1) / 5) % 3 = 2 := by
  have hq2 : q % 2 = 1 := by omega
  have h5 := five_dvd hq2
  have hmod := four_pow_mod_three hq
  obtain ⟨t, ht⟩ := h5
  have h5t : 5 * t % 3 = 2 := by rw [← ht]; exact hmod
  have ht3 : t % 3 = 1 := by omega
  rw [← ht, Nat.mul_div_cancel_left _ (by decide : (0:Nat) < 5)]
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro q hq hq1200 hq8
  refine ⟨1, (2 ^ (2 * q) + 1) / 5, ?_, ?_⟩
  · exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2.quotient_mod_three hq8
  · simp only [pow_one]
    exact dvd_rfl
