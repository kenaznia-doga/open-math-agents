import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace OMA

/-- A prime of the form 4q+1 supplies a first-power witness for q = 2 mod 3, q odd. -/
private theorem primeWitness {q : ℕ} (hq : 1 < q) (ho : Odd q) (h3 : q % 3 = 2)
    (hp : (4*q+1).Prime) : ∃ x : ℕ, x%3=2 ∧ x ∣ (2^(2*q)+1)/5 := by
  let p := 4*q+1
  have he : p = 4*q+1 := rfl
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
  have hf : 5 ∣ 2^(2*q)+1 := by
    simpa [pow_mul] using (show Odd q from ⟨j,hj⟩).nat_add_dvd_pow_add_pow 4 1
  refine ⟨p,by omega,?_⟩
  exact Nat.dvd_div_of_mul_dvd ((Nat.coprime_primes (by decide : Nat.Prime 5) hp).mpr (by omega) |>.mul_dvd_of_dvd_of_dvd hf hd)

end OMA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro q hq hlarge h8 h3 hfail
  have ho : Odd q := Nat.odd_iff.mpr (by omega)
  have hq1 : 1 < q := by have := hq.two_le; omega
  by_cases hex : ∃ k : ℕ, 0 < k ∧ q^k % 3 = 1 ∧ (4*q^k+1).Prime
  · obtain ⟨k, hk, hm, hp⟩ := hex
    obtain ⟨x, hx, hd⟩ := OMA.primeWitness (one_lt_pow' hq1 hk.ne') (ho.pow) hm hp
    exact ⟨k, x, hx, hd⟩
  · exfalso
    apply hfail 1 (by norm_num) (by simpa using h3)
    exact fun hp => hex ⟨1, by norm_num, by simpa using h3, by simpa using hp⟩
