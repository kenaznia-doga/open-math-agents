import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n _hn S R _h4 _h2 _hsum _heven _hmod3 _hS _hR _hdiv p hpR
  exfalso
  obtain ⟨hp, hp2, _⟩ := Finset.mem_filter.mp hpR
  have hmem : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
  have hpos : 0 < p ^ n.factorization p := pow_pos (Nat.pos_of_mem_primeFactors hp) _
  have hdvd : p ∣ p ^ n.factorization p := dvd_pow_self p (Nat.pos_of_mem_primeFactors hp).ne'
  have hdvd2 : p ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ q ∈ S, q) := by
    apply dvd_mul_of_dvd_left
    exact Finset.dvd_prod_of_mem _ hpR
  have hSprod : p ∣ ∏ q ∈ S, ordCompl[2] (1 + q) := _hdiv ▸ hdvd2
  have hSne : ∏ q ∈ S, ordCompl[2] (1 + q) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro q _
    exact ordCompl_ne_zero (by norm_num) _
  have := Nat.Prime.dvd_of_dvd_pow (Nat.prime_of_mem_primeFactors hp) hSne hSprod
  obtain ⟨q, hq, hpq⟩ := Finset.dvd_prod_iff.mp this
  obtain ⟨hqS, hqdvd⟩ := hq
  obtain ⟨-, hq2, hqfac⟩ := Finset.mem_filter.mp hqS
  have hqne : q ≠ 2 := hq2
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
  have hqodd : q % 2 = 1 := by
    obtain ⟨m, hm⟩ := hqprime.odd_of_ne_two hqne
    omega
  have hq1 : q ≠ 1 := hqprime.ne_one
  have hqfac1 : n.factorization q = 1 := hqfac
  have hqval : ordCompl[2] (1 + q) = 1 := by
    rw [hqfac1, pow_one]
    exact ordCompl_eq_one_of_odd (by omega)
  rw [hqval] at hqdvd
  exact hqprime.ne_one (Nat.dvd_one.mp hqdvd)
