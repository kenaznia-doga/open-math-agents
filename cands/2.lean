import OMAReductions.R_oeis_a276464_R1

theorem OMA.solution : OMA.R_oeis_a276464_R1.H1 := by
  intro x hx hbit y hy
  have hfib : 75025 ≤ Nat.fib 1000000 := by decide +kernel
  have hx' : 75025 ≤ x := le_trans hfib hx
  nlinarith [hy, sq_nonneg y, Nat.cast_nonneg (α := ℤ) x]
