import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2
-- Credit: @dogaozden
-- H1 := ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →     ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,       let b := 2^a*c       let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)       let m := ∏ l ∈ T, l       let A := u*(∏ l ∈ T, (1+l))       let B := (2*b)*m       let n := A/(A.gcd B)       let v := B/(A.gcd B)       let k := (n+1).gcd v       let P := (n+1)/k       5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → k.Coprime m →       (let x := P.minFac        let y := P/x        x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧         P=x*y ∧ v=k*((1+x)*(1+y)) ∧         let W := insert n (insert x (insert y T))         4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →         P ≤ K*(v/k-P)


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro c hc _hpow
  refine ⟨1, ?_⟩
  intro a T
  dsimp only
  intro _ha _hn hndiv k _
  intro hfork
  rcases hfork with ⟨_hxy, _hxn, _hyn, _hxT, _hyT, _hnT, hP, hv, _hcard, _hsub, _hprime⟩
  -- From v = k*((1+x)*(1+y)) and P = x*y.
  -- Goal: P <= 1 * (v/k - P), i.e. P <= v/k - P.
  -- We use that P divides v/k: v/k = (1+x)*(1+y) = P + (1+x+y), so v/k - P = 1+x+y >= 1.
  by_cases hk : k = 0
  · subst hk
    rw [hv] at *
    simp at *
    omega
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  have hdiv : k * ((1 + P.minFac) * (1 + P / P.minFac)) = v := by
    rw [hv, hP]
    ring_nf
  rw [hP] at hdiv ⊢
  -- Now the goal is x*y <= v/k - x*y where v = k*((1+x)*(1+y)).
  have hval : v / k = (1 + P.minFac) * (1 + P / P.minFac) := by
    rw [← hdiv, Nat.mul_div_cancel_left _ hkpos]
  rw [hval]
  -- Goal: P.minFac * (P / P.minFac) <= (1+P.minFac)*(1+P/P.minFac) - P.minFac*(P/P.minFac)
  have hrew : (1 + P.minFac) * (1 + P / P.minFac)
      = P.minFac * (P / P.minFac) + (1 + P.minFac + P / P.minFac) := by ring
  rw [hrew, Nat.add_sub_cancel_left]
  nlinarith [Nat.zero_le P.minFac, Nat.zero_le (P / P.minFac)]
