import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro j
  refine ⟨0, ?_⟩
  intro n hn hnsq S hS hS128 hSprod h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 h5prod h2card h32 h65537 h3j hcard hmem hne h128 hA
  show ∀ p ∈ S, p ∣ 2 ^ padicValNat 2 n + 1 → padicValNat 2 n / 128 < p →
      ∃ d : ℕ, 0 < d ∧ d ≤ padicValNat 2 n / 128 ∧ p ∣ 2 ^ d - 1
  intro p hp hpdvd hpgt
  have hpprime : p.Prime := (hS p).mp hp |>.1
  have hp2 : p ≠ 2 := (hS p).mp hp |>.2.1
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact (Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun h => hp2 (((Nat.dvd_prime hpprime).mp h).resolve_left (by decide)).symm)
  have hle : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
  have hmod := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hpprime] at hmod
  have hdvd : p ∣ 2 ^ (p - 1) - 1 :=
    (Nat.modEq_iff_dvd' hle).mp hmod.symm
  refine ⟨p - 1, by have := hpprime.two_le; omega, by omega, hdvd⟩
