import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3

open scoped Classical

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R3.H1 := by
  intro q hq hmer
  have hq2 : q ≠ 2 := by
    rintro rfl
    norm_num at hmer
  haveI : Fact q.Prime := ⟨hq⟩
  have hqpos : 0 < q := hq.pos
  -- 1 + q = 2 ^ v with v = factorization 2
  have hm := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  rw [hmer, mul_one] at hm
  have hq_eq : 1 + q = 2 ^ (1 + q).factorization 2 := hm.symm
  -- q divides 2 ^ v - 1
  have hdvd : (q : ZMod q) ∣ 0 := dvd_refl _
  have hpow : (2 : ZMod q) ^ (1 + q).factorization 2 = 1 := by
    have : ((1 + q : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      have : (q : ZMod q) = 0 := ZMod.natCast_self q
      rw [this]; ring
    rw [hq_eq] at this
    push_cast at this
    exact this
  have hne : (2 : ZMod q) ≠ 1 := by
    intro h
    have : ((2 : ZMod q) - 1) = 0 := by rw [h]; ring
    have hq2' : (q : ZMod q) = 0 := ZMod.natCast_self q
    -- 2 - 1 = 1, so q divides 1
    have h1 : ((1 : ℕ) : ZMod q) = 0 := by
      have : ((2 : ZMod q) - 1) = ((1 : ℕ) : ZMod q) := by push_cast; ring
      rw [← this]; exact this
    have := (ZMod.natCast_eq_zero_iff 1 q).mp h1
    omega
  have horder : orderOf (2 : ZMod q) ∣ (1 + q).factorization 2 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact hpow
  -- factorization 2 is prime
  have hprime : ((1 + q).factorization 2).Prime := by
    have h1 : 1 + q ≠ 1 := by omega
    have := Nat.prime_of_factorization_pos (p := 2) (n := 1 + q) ?_
    · exact this
    rw [Nat.factorization_eq_zero_iff]
    intro h
    have : q = 0 := by omega
    omega
  -- orderOf is not 1
  have hord_ne : orderOf (2 : ZMod q) ≠ 1 := by
    intro h
    rw [orderOf_eq_one_iff] at h
    exact hne h
  -- orderOf divides prime and is not 1, so equals the prime
  have hpos : 0 < orderOf (2 : ZMod q) := orderOf_pos _
  rcases hprime.eq_one_or_self_of_dvd _ horder with h | h
  · exact absurd h hord_ne
  · exact h
