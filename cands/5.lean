import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace OMA

private theorem primeWitness {q : ℕ} (hq : 1 < q) (ho : Odd q) (h3 : q % 3 = 1)
    (hp : (4*q+1).Prime) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ orderOf (2 : ZMod r) = 4*q := by
  let p := 4*q+1
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨j,hj⟩ := ho
  have h8 : p%8=5 := by omega
  have hchar := legendreSym.at_two (p := p) (by omega)
  rw [ZMod.χ₈_nat_mod_eight, h8] at hchar
  have hs : legendreSym p 2 = -1 := hchar.trans (by decide)
  have hpow := legendreSym.eq_pow p 2
  rw [hs, show p/2=2*q by omega] at hpow
  have hd : p ∣ 2^(2*q)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at hpow ⊢
    rw [← hpow]; simp
  have hne5 : p ≠ 5 := by omega
  have hneg : (2 : ZMod p)^(2*q) = -1 := by
    have h1 : ((2^(2*q)+1 : ℕ) : ZMod p) = 0 := by
      exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h1; linear_combination h1
  have hord : orderOf (2 : ZMod p) = 4*q := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · rw [show 4*q = 2*(2*q) by ring, pow_mul, hneg]; ring
    · intro l hl hld
      have hlq : l = 2 ∨ l = q := by
        rcases hl.dvd_mul.mp (by omega : l ∣ 2^2 * q) with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h)
          exact Or.inl this
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl hq).mp h)
      rcases hlq with rfl | rfl
      · rw [show 4*q/2 = 2*q by omega, hneg]; decide
      · rw [show 4*q/q = 4 by omega]
        intro h
        have h16 : ((16 : ℕ) : ZMod p) = 1 := by
          have : ((2:ZMod p)^4 : ZMod p) = 1 := h
          push_cast; linear_combination this
        have hdvd : p ∣ 15 := by
          have := (ZMod.natCast_eq_natCast_iff' 16 1 p).mp (by push_cast; linear_combination h16)
          omega
        have := Nat.le_of_dvd (by norm_num) hdvd
        omega
  exact ⟨p, hp, hne5, by omega, hord⟩

end OMA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro q hq hlarge h8 h3 hfail
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hq1 : 1 < q := by have := hq.two_le; omega
  by_cases hex : ∃ k : ℕ, 0 < k ∧ q^k % 3 = 1 ∧ (4*q^k+1).Prime
  · obtain ⟨k, hk, hm, hp⟩ := hex
    obtain ⟨r, hr, h5, h3', hord⟩ :=
      OMA.primeWitness (one_lt_pow' hq1 hk.ne') (ho.pow) hm hp
    exact ⟨k, r, hr, h5, h3', hord⟩
  · exfalso
    apply hfail 1 (by norm_num) (by simpa using h3)
    exact fun hp => hex ⟨1, by norm_num, by simpa using h3, by simpa using hp⟩
