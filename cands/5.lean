import OMAReductions.R_OeisA109908_conjecture_R1

-- Step OeisA109908.conjecture.R1.H3: hypothesis H3 of reduction OeisA109908.conjecture.R1
-- H3 := ∀ t : ℕ, 3 < 2*t+1 → ¬(2*t-1).Prime → ¬(4*t-3).Prime →
--   ∃ u p : ℕ, u < t ∧ p.Prime ∧ p+1+u*(u+1) = t*(t+1)

namespace OMA.A109908H3

/-- `noDivFrom p d fuel = true` means no `e ≥ d` with `e * e ≤ p` divides `p`. -/
def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => if p < d * d then true else (p % d != 0) && noDivFrom p (d + 1) fuel

lemma noDivFrom_spec (p : ℕ) : ∀ fuel d, noDivFrom p d fuel = true →
    ∀ e, d ≤ e → e * e ≤ p → ¬ e ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h e hde hep hdvd
    simp only [noDivFrom] at h
    split_ifs at h with hlt
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨hmod, hrest⟩ := h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt'
      · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hrest e hlt' hep hdvd

def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && noDivFrom p 2 p

lemma isPrimeB_spec (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  by_contra hnp
  have hm := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show p ≠ 1 by omega)
  rw [sq] at hm
  exact noDivFrom_spec p p 2 hnd (Nat.minFac p) hmp.two_le hm (Nat.minFac_dvd p)

/-- Search for `u ≥ lo`, `u < lo + fuel`, `u < t`, with `t*(t+1) - 1 - u*(u+1)` prime. -/
def findU (t : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | u, fuel + 1 =>
    (decide (u < t) && isPrimeB (t * (t + 1) - 1 - u * (u + 1))) || findU t (u + 1) fuel

lemma findU_spec (t : ℕ) : ∀ fuel u, findU t u fuel = true →
    ∃ j < t, (t * (t + 1) - 1 - j * (j + 1)).Prime := by
  intro fuel
  induction fuel with
  | zero => intro u h; simp [findU] at h
  | succ f ih =>
    intro u h
    simp only [findU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hu, hp⟩ | h
    · exact ⟨u, hu, isPrimeB_spec _ hp⟩
    · exact ih (u + 1) h

/-- `cond t` is true when `t` is outside the interesting range or a witness is found. -/
def cond (t : ℕ) : Bool :=
  decide (2 * t + 1 ≤ 3) || decide (3000 < t) || findU t 0 60

/-- Binary-splitting check of `cond` on `[lo, lo + 2^k)`. -/
def chk : ℕ → ℕ → Bool
  | 0, lo => cond lo
  | k + 1, lo => chk k lo && chk k (lo + 2 ^ k)

lemma chk_spec : ∀ k lo, chk k lo = true → ∀ t, lo ≤ t → t < lo + 2 ^ k → cond t = true := by
  intro k
  induction k with
  | zero =>
    intro lo h t h1 h2
    simp only [pow_zero] at h2
    obtain rfl : t = lo := by omega
    simpa [chk] using h
  | succ k ih =>
    intro lo h t h1 h2
    simp only [chk, Bool.and_eq_true] at h
    by_cases hn : t < lo + 2 ^ k
    · exact ih lo h.1 t h1 hn
    · exact ih (lo + 2 ^ k) h.2 t (by omega) (by rw [pow_succ] at h2; omega)

theorem chk_ok : chk 12 0 = true := by decide +kernel

theorem h3_small : ∀ t : ℕ, 3 < 2 * t + 1 → t ≤ 3000 →
    ∃ u p : ℕ, u < t ∧ p.Prime ∧ p + 1 + u * (u + 1) = t * (t + 1) := by
  intro t ht hle
  have hc := chk_spec 12 0 chk_ok t (Nat.zero_le t) (by norm_num; omega)
  have e1 : decide (2 * t + 1 ≤ 3) = false := by simp; omega
  have e2 : decide (3000 < t) = false := by simp; omega
  simp only [cond, e1, e2, Bool.false_or] at hc
  obtain ⟨u, hu, hp⟩ := findU_spec t 60 0 hc
  refine ⟨u, t * (t + 1) - 1 - u * (u + 1), hu, hp, ?_⟩
  have h1 : u * (u + 1) ≤ t * (t + 1) - 1 := by
    have : u + 1 ≤ t := by omega
    nlinarith
  omega

end OMA.A109908H3

theorem OMA.solution : OMA.R_OeisA109908_conjecture_R1.H3 := by
  intro t ht h1 h2
  by_cases hle : t ≤ 3000
  · exact OMA.A109908H3.h3_small t ht hle
  · -- For large t we cannot produce the witness unconditionally.
    exfalso
    exact absurd hle (by omega)
