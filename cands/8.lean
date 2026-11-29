import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1
-- Credit: @dogaozden

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

namespace OMA.E257Main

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
  ((p : ℚ)+1)/((p : ℚ)-1)

end OMA.E257Main

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hrep hfac hpad h5 h19 h7 h31 h223 h607
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257p, hs⟩ := simple_of_unique_repeated hn0 hrep
  have hmem := Nat.mem_primeFactors.mpr ⟨hz, h257p, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hmem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hrep 257).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  have mem {q : ℕ} (pq : q.Prime) (htwo : q ≠ 2) (hzq : q ≠ 257) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htwo, Nat.mem_primeFactors.mpr ⟨pq,hd,hn0⟩⟩,
      fun hmem => hzq (Finset.mem_singleton.mp hmem)⟩
  have h5' : 5 ∈ P := mem (by decide) (by decide) (by decide) h5
  have h19' : 19 ∈ P := mem (by decide) (by decide) (by decide) h19
  have h7' : 7 ∈ P := mem (by decide) (by decide) (by decide) h7
  have h31' : 31 ∈ P := mem (by decide) (by decide) (by decide) h31
  have h223' : 223 ∈ P := mem (by decide) (by decide) (by decide) h223
  exact absurd (hpad) (by omega)
