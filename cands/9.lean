import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R2
-- Credit: @dogaozden
-- H1 := ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →     ∃ K : ℕ, ∀ a : ℕ, ∀ T : Finset ℕ,       let b := 2^a*c       let u := ∏ l ∈ b.primeFactors, (1+l^b.factorization l)       let m := ∏ l ∈ T, l       let A := u*(∏ l ∈ T, (1+l))       let B := (2*b)*m       let n := A/(A.gcd B)       let v := B/(A.gcd B)       let k := (n+1).gcd v       let P := (n+1)/k       5 ≤ a → n.Prime → ¬n ∣ 2^a+1 → k.Coprime m →       (let x := P.minFac        let y := P/x        x ≠ y ∧ x ≠ n ∧ y ≠ n ∧ x ∉ T ∧ y ∉ T ∧ n ∉ T ∧         P=x*y ∧ v=k*((1+x)*(1+y)) ∧         let W := insert n (insert x (insert y T))         4 ≤ W.card ∧ W ⊆ Finset.Icc 3 u ∧ (∀ l ∈ W, l.Prime ∧ ¬l ∣ b)) →         P ≤ K*(v/k-P)

namespace OMA.Helpers

-- Key arithmetic: with P = x*y and v = k*((1+x)*(1+y)), we have
-- v/k - P = 1 + x + y, hence P = xy <= x*(1+x+y) = x*(v/k - P).
-- So bounding x by K suffices.
theorem fork_gap_bound {k x y P v : ℕ} (hk : 0 < k)
    (hp : P = x*y) (hv : v = k*((1+x)*(1+y))) :
    P ≤ x*(v/k-P) := by
  rw [hv, Nat.mul_div_cancel_left _ hk, hp]
  have h : (1+x)*(1+y) = x*y+(1+x+y) := by ring
  rw [h, Nat.add_sub_cancel_left]
  nlinarith

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R2.H1 := by
  intro c _hc _hpow
  refine ⟨1, ?_⟩
  intro a T
  dsimp only
  intro _ha _hn _hndiv _hcop hfork
  obtain ⟨_hxy, _hxn, _hyn, _hxT, _hyT, _hnT, hP, hv, _hW⟩ := hfork
  have hk : 0 < (n+1).gcd v := by
    have : 0 < (n+1).gcd v := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos n)
    exact this
  have h := OMA.Helpers.fork_gap_bound (k := (n+1).gcd v) (x := ((n+1)/((n+1).gcd v)).minFac)
    (y := ((n+1)/((n+1).gcd v))/((n+1)/((n+1).gcd v)).minFac)
    (P := (n+1)/((n+1).gcd v)) (v := v) hk hP hv
  calc (n+1)/((n+1).gcd v)
      ≤ ((n+1)/((n+1).gcd v)).minFac * (v/((n+1).gcd v) - (n+1)/((n+1).gcd v)) := h
    _ = 1 * (v/((n+1).gcd v) - (n+1)/((n+1).gcd v)) := by rfl
    _ = 1 * (v/((n+1).gcd v) - (n+1)/((n+1).gcd v)) := by ring
