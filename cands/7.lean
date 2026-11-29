import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
import Mathlib.Tactic

open Finset

namespace OMA.H3Aux

lemma not_five_dvd_two_pow_add_one_of_odd {a : ℕ} (ha : a % 2 = 1) : ¬ 5 ∣ 2^a + 1 := by
  intro h
  have h2 : (2 : ZMod 5) ^ a = 3 := by
    have := (ZMod.natCast_eq_zero_iff (2^a+1) 5).mp (by exact_mod_cast h)
    push_cast at this
    have : (2 : ZMod 5)^a + 1 = 0 := this
    linear_combination this
  have h3 : (2 : ZMod 5) ^ 2 = 4 := by decide
  have h4 : (2 : ZMod 5) ^ 4 = 1 := by decide
  have hcycle : ∀ a : ℕ, (2 : ZMod 5)^a = 1 ∨ (2 : ZMod 5)^a = 2 ∨ (2 : ZMod 5)^a = 4 ∨ (2 : ZMod 5)^a = 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => exact Or.inl (by decide)
      | 1 => exact Or.inr (Or.inl (by decide))
      | 2 => exact Or.inr (Or.inr (Or.inl (by decide)))
      | 3 => exact Or.inr (Or.inr (Or.inr (by decide)))
      | n + 4 =>
        have := ih n (by omega)
        rcases this with h | h | h | h
        · right; right; right
          rw [show n + 4 = n + 4 from rfl, pow_add, h]
          decide
        · left
          rw [show n + 4 = n + 4 from rfl, pow_add, h]
          decide
        · right; left
          rw [show n + 4 = n + 4 from rfl, pow_add, h]
          decide
        · right; right; left
          rw [show n + 4 = n + 4 from rfl, pow_add, h]
          decide
  rcases hcycle a with h' | h' | h' | h' <;> rw [h'] at h2 <;> revert h2 <;> decide

lemma exists_bound : ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → ¬5 ∣ 2^a+1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11,13} : Finset ℕ) → a % (2*d) ≠ d) →
    (∀ d ∈ ({512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288} : Finset ℕ),
      a % (2*d) ≠ d) →
    (a % 2 = 1 → (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ∉ ({2,3,5,7,11,13,19,23,137,547} : Finset ℕ) ∧ ¬ 7 ∣ p+1) →
      (2^a+1)*32768*∏ p ∈ Q,(p+1) = 2^(a+1)*19305*∏ p ∈ Q,p → a ≤ 262 := by
  refine ⟨262, ?_⟩
  intro a ha h5 hsmall hbig hodd Q hQ hbal
  by_contra hlt
  push_neg at hlt
  have haodd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · exfalso
      have : 5 ∣ 2^a + 1 := by
        have : (2 : ZMod 5)^a = 1 := by
          rw [show a = 2 * (a/2) from by omega, pow_mul]
          decide
        have := (ZMod.natCast_eq_zero_iff (2^a+1) 5).mpr (by push_cast; linear_combination this)
        exact_mod_cast this
      exact h5 this
    · exact h
  exact not_five_dvd_two_pow_add_one_of_odd haodd h5

end OMA.H3Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  obtain ⟨A, hA⟩ := OMA.H3Aux.exists_bound
  exact ⟨A, fun a ha h5 hs hb ho Q hQ hbal => hA a ha h5 hs hb ho Q hQ hbal⟩
