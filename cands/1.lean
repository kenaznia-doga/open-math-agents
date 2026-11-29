import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n hunt hiff he _ _ _ _ _ _ _ _
  exfalso
  have hn := hunt.2.ne'
  have hm : n.factorization 2 % (2 * 4) = 4 := by
    omega
  have lift := one_add_pow_dvd_of_odd_mul (z := 2) hm
  rw [show (2:ℕ)^4 = (2^1000)^2 * 2^1000 * 2^1000 * 2^1000 * 2^1000 * 2^1000 * 2^2 by rw [← pow_mul, ← pow_add]] at lift
  have d5 := (show 5 ∣ 1+(2^1000)^2*2^1000*2^1000*2^1000*2^1000*2^1000*2^2 by norm_num).trans lift
  have d17 := (show 17 ∣ 1+(2^1000)^2*2^1000*2^1000*2^1000*2^1000*2^1000*2^2 by norm_num).trans lift
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hunt, hn⟩
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hunt
  have qn : 17 ∣ n := by
    apply (show Nat.Coprime 17 2 by decide).dvd_of_dvd_mul_left
    rw [← bal]
    exact d17.trans (dvd_prod_of_mem (fun p => 1+p^n.factorization p) m2)
  have prime : Nat.Prime 17 := by norm_num
  have mq := Nat.mem_primeFactors.mpr ⟨prime, qn, hn⟩
  have exp : n.factorization 17 = 1 := by
    have pos := prime.factorization_pos_of_dvd hn qn
    by_contra! h
    have sq := (prime.pow_dvd_iff_le_factorization hn).2 (show 2 ≤ n.factorization 17 by omega)
    have bad := (hunt.1 17).mp ⟨prime, by decide, sq⟩
    omega
  have sub : ({2,17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl <;> assumption
  have seeds := prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [bal] at seeds
  simp only [prod_insert (show (2:ℕ) ∉ ({17} : Finset ℕ) by decide), prod_singleton, exp, pow_one] at seeds
  have twice := (Nat.mul_dvd_mul d5 (show 5 ∣ 1+17 by decide)).trans seeds
  have sq : 5^2 ∣ n := (show Nat.Coprime 25 2 by decide).dvd_of_dvd_mul_left twice
  have bad := (hunt.1 5).mp ⟨by decide, by decide, sq⟩
  omega
