import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hrep hmod hpad h5 h19 h7 h31 h223 h607
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn0 hrep
  have hzmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h5mem : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩⟩, by decide⟩
  have h19mem : 19 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h19, hn0⟩⟩, by decide⟩
  have h7mem : 7 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h7, hn0⟩⟩, by decide⟩
  have h31mem : 31 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h31, hn0⟩⟩, by decide⟩
  have h223mem : 223 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, h223, hn0⟩⟩, by decide⟩
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (e := n.factorization 257) hz) E
  have h607mem : 607 ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ)) :=
    unique 607 (by norm_num) (by decide) (by decide) 5 h5mem 607 (by norm_num) (by decide) (by decide)
  exact absurd h607mem h607
