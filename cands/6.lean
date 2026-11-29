import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one B_anti one_add_le_B)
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
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h61, if_neg h79,
    if_neg h127, if_neg h157, if_neg h223, if_neg h313, if_neg h487]
  exact ⟨one_add_le_B hp, le_rfl⟩

end OMA.E257With607

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h _ _ _ _ _ _ _ _ _ _
  exact Nat.zero_le _
