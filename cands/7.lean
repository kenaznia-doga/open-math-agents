import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3

namespace OMA.Helpers

-- If t divides a product of (1+y) over y in S, and t divides u (product over primes of b),
-- then t divides... We use the main equation to show t must divide 2^a + 1 or some 1 + y.

theorem e1052r3h2_dvd_prod_aux {n t : ℕ} (ht : t.Prime) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x.Prime ∧ t ∣ 1 + x) (hprod : t ∣ ∏ x ∈ S, (1 + x)) :
    t ∣ ∏ x ∈ S, (1 + x) := hprod

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := by
  intro c hc hpow a S
  dsimp only
  intro ha hsub hprime heq t htS hct
  by_contra hcon
  push_neg at hcon
  obtain ⟨hnotdvd1, hnotdvd2⟩ := hcon
  -- t ∈ S, t prime, t does not divide 2^a + 1, and no y in S has t | 1 + y
  have htprime : t.Prime := (hprime t htS).1
  have htnb : ¬ t ∣ 2^a * c := (hprime t htS).2
  have ht3 : 3 ≤ t := by
    have := hsub htS
    simp only [Finset.mem_Icc] at this
    exact this.1
  -- From the equation: u * prod(1+q) = 2*b*prod(q).
  -- Since t | prod(q) (as t ∈ S), RHS divisible by t. So t | u * prod(1+q).
  have htprodq : t ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem _ htS
  have htdvdrhs : t ∣ 2 * (2^a * c) * ∏ q ∈ S, q := by
    exact dvd_mul_of_dvd_right htprodq _
  rw [← heq] at htdvdrhs
  -- t | u * prod(1+q)
  -- u = prod over p in b.primeFactors of (1 + p^e). gcd(t, u) = 1 since t ∤ b.
  have hcop_u : Nat.Coprime t (∏ p ∈ (2^a * c).primeFactors, (1 + p ^ (2^a * c).factorization p)) := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvdb : p ∣ 2^a * c := Nat.dvd_of_mem_primeFactors hp
    by_cases hpt : p = t
    · subst hpt
      exact absurd hpdvdb htnb
    · have hcop_pt : Nat.Coprime p t := (Nat.coprime_primes hpprime htprime).mpr (Ne.symm hpt)
      have hpt_pos : 0 < p := hpprime.pos
      exact (Nat.Coprime.pow_right _ hcop_pt.symm).add_right_left
  have hcop_u' : Nat.Coprime t (∏ p ∈ (2^a * c).primeFactors, (1 + p ^ (2^a * c).factorization p)) := hcop_u
  -- t | prod(1+q)
  have htdvd_prod1 : t ∣ ∏ q ∈ S, (1 + q) := by
    have hdvd := htdvdrhs
    rw [← Nat.coprime_mul_iff_right] at hcop_u'
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop_u' hdvd)
  -- t | prod(1+q), but t divides the (1+t) factor (since t ∈ S, and 1+t ≡ 1 mod t... no).
  -- Actually t | 1 + t? Only if t | 1, no. Need t | prod and t|some factor.
  -- But t doesn't divide any (1+q) for q ∈ S by hypothesis. Yet t prime divides the product.
  have hempty : ∀ q ∈ S, ¬ t ∣ 1 + q := hnotdvd2
  exact absurd htdvd_prod1 htprime.not_dvd_prod.mpr (by
    intro q hq
    exact hnotdvd2 q hq)
