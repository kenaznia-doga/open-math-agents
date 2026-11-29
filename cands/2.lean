import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
-- Credit: @dogaozden

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one B_anti one_add_le_B prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

namespace OMA.E257With607

def weight (p : ℕ) : ℚ :=
  if p = 3 then 2048 / 1251 else
  if p = 5 then 512 / 417 else
  if p = 7 then 1024 / 891 else
  if p = 31 then 2560512 / 2434513 else
  if p = 61 then 2480496 / 2434513 else
  if p = 79 then 1280 / 1251 else
  if p = 127 then 640128 / 634873 else
  if p = 157 then 1264 / 1251 else
  if p = 223 then 896 / 891 else
  if p = 313 then 1256 / 1251 else
  if p = 487 then 2440488 / 2434513 else
  if p = 607 then 608 / 606 else
  ((p : ℚ)+1)/((p : ℚ)-1)

lemma weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h79 : p = 79
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  by_cases h157 : p = 157
  · subst p; norm_num [weight]
  by_cases h223 : p = 223
  · subst p; norm_num [weight]
  by_cases h313 : p = 313
  · subst p; norm_num [weight]
  by_cases h487 : p = 487
  · subst p; norm_num [weight]
  by_cases h607 : p = 607
  · subst p; norm_num [weight]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h61, if_neg h79,
    if_neg h127, if_neg h157, if_neg h223, if_neg h313, if_neg h487, if_neg h607]
  exact ⟨one_add_le_B hp, le_rfl⟩

end OMA.E257With607

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hrep hmod hpad dvd5 dvd19 dvd7 dvd31 dvd223 ndvd607
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn0 hrep
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he := (hz.pow_dvd_iff_le_factorization hn0).mp ((hrep 257).mpr rfl).2.2
  have h5 : 5 ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
      Nat.mem_primeFactors.mpr ⟨by decide, dvd5, hn0⟩⟩, by decide⟩
  have h607 : 607 ∉ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ)) := by
    intro hmem
    exact ndvd607 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2)
  have h19 : 19 ∉ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ)) := by
    intro hmem
    have hd := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2
    have h19p : Nat.Prime 19 := by norm_num
    have : 19 = 257 := Nat.prime_dvd_prime_iff_eq h19p hz |>.mp hd
    omega
  exact Nat.zero_le _
