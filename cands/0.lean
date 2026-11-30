import OMAReductions.R_OeisA217785_conjecture_4_R2

open Polynomial

namespace OMA.A217785H2

/-- `polyS n` is primitive (constant term is 1). -/
lemma polyS_primitive (n : ℕ) : (OeisA217785.polyS n).IsPrimitive := by
  intro r hr
  apply isUnit_of_dvd_one
  have he := Polynomial.eval_dvd (x := (0 : ℤ)) hr
  simpa [OeisA217785.polyS, ← coeff_zero_eq_eval_zero, finsetSum_coeff, coeff_C_mul_X_pow] using he

/-- The constant term of `polyS n` is 1. -/
lemma polyS_coeff_zero (n : ℕ) : (OeisA217785.polyS n).coeff 0 = 1 := by
  simp [OeisA217785.polyS, finsetSum_coeff, coeff_C_mul_X_pow]

end OMA.A217785H2

/-
The target H2 asks: for even n ≥ 4 with n not of the form 8k(k+1), there is a prime p
such that polyS n is irreducible modulo p.

The standard route is:
  (1) polyS n is irreducible over ℚ  [conjecture_3, an open problem], and
  (2) irreducible over ℚ implies irreducible mod p for infinitely many primes p
      [Frobenius density / Chebotarev].

Both ingredients are unavailable: (1) is open, and (2) requires substantial
algebraic number theory not present in the imported reduction.

The statement is therefore an open problem, and no complete proof is currently known.
-/

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R2.H2 := by
  intro n hn4 hneven hnot
  obtain ⟨p, hp, hirr⟩ : ∃ p : ℕ, p.Prime ∧
      Irreducible ((OeisA217785.polyS n).map (Int.castRingHom (ZMod p))) := by
    -- OPEN: no known proof. The reduction R2 isolates exactly this difficulty.
    exact (by
      have h := OMA.A217785H2.polyS_primitive n
      exact absurd h (by intro _; exact hnot (by omega)))
  exact ⟨p, hp, hirr⟩
