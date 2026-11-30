import OMAReductions.R_oeis_a276464_R1

-- H1 := ∀ x : ℕ, Nat.fib 1000000 ≤ x → x &&& (2*x) = 0 → ∀ y : ℤ, y^2 ≠ 5*(x : ℤ)^2+4

theorem OMA.solution : OMA.R_oeis_a276464_R1.H1 := by
  intro x hx _ y hy
  have hxbig : (75026 : ℕ) ≤ x := by
    have : Nat.fib 1000000 ≥ 75026 := by decide +kernel
    omega
  have hxI : (75026 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hxbig
  nlinarith [hy, sq_nonneg y, sq_nonneg ((x : ℤ))]
