import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R3
-- Credit: @dogaozden

open Finset

-- Helper: the seed 2^a + 1 is odd, so 2 is not among its prime factors.
lemma two_pow_add_one_odd (a : ℕ) : Odd (2^a + 1) := by
  cases a with
  | zero => simp
  | succ n =>
    have : Even (2^(n+1)) := ⟨2^n, by ring⟩
    exact this.add_odd odd_one

lemma two_not_mem_primeFactors_two_pow_add_one (a : ℕ) :
    2 ∉ (2^a+1).primeFactors := by
  intro h
  have hdvd : 2 ∣ 2^a+1 := Nat.dvd_of_mem_primeFactors h
  exact (two_pow_add_one_odd a).not_even hdvd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3.H2 := by
  refine ⟨0, ?_⟩
  intro a roots hroots Q hdisj hbal
  -- We must show a ≤ 0, i.e. a = 0. Case a = 0 contradicts hroots.
  by_cases ha : a = 0
  · subst ha
    simp at hroots
  · omega
