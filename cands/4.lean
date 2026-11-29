import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3
import Mathlib

open scoped Classical

namespace OMA.P_Erdos1052_ordermersenne

theorem step (q : ℕ) (hq : q.Prime) (hc : ordCompl[2] (1 + q) = 1) :
    orderOf (2 : ZMod q) = (1 + q).factorization 2 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact absurd hq (by decide)
  set e := (1 + q).factorization 2 with he
  have hproj := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hc, mul_one] at hproj
  have h2e : 2 ^ e = 1 + q := hproj
  have hdvd : 2 ^ e ≡ 1 [MOD q] := by
    rw [h2e]
    exact Nat.ModEq.refl _
  have h1 : (2 : ZMod q) ^ e = 1 := by
    have := (ZMod.natCast_eq_natCast_iff' (2 ^ e) 1 q).mpr (by rw [h2e]; exact Nat.dvd_refl _)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at this
    exact this
  have h2 : (2 : ZMod q) ≠ 1 := by
    intro h
    have := (ZMod.natCast_eq_natCast_iff' 2 1 q).mp (by rw [Nat.cast_ofNat, Nat.cast_one] at h; exact h)
    omega
  have hord : orderOf (2 : ZMod q) ∣ e := orderOf_dvd_iff_pow_eq_one.mpr h1
  have hpos : 0 < e := by
    rw [he]
    exact Nat.factorization_pos_of_prime (by norm_num) (by omega)
  have hprime : e.Prime := by
    rw [he]
    refine Nat.Prime.factorization_prime ?_ (by omega)
    exact Nat.prime_iff.mp (by norm_num)
  rcases hprime.eq_one_or_self_of_dvd _ hord with h | h
  · exfalso
    rw [h, pow_one] at h1
    exact h2 h1
  · exact h

end OMA.P_Erdos1052_ordermersenne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 :=
  OMA.P_Erdos1052_ordermersenne.step
