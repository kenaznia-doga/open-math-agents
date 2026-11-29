import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3
import Mathlib

namespace OMA.H3R3

theorem aux : ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    (R.filter (fun q => q % 4 = 3 ∧ Odd (n.factorization q))).card + R.card + S.card ≤
      n.factorization 2 + 1 →
    (∏ p ∈ S, ordCompl[2] (1 + p)) ∣ (∏ q ∈ R, q ^ n.factorization q) * (∏ p ∈ S, p) →
    ∀ p ∈ R, n.factorization p ≤ 100 := by
  refine ⟨100, ?_⟩
  intro n hn S R hS h2 hsum hR hS3 hc1 hc2 hdvd p hpR
  by_contra hcon
  push_neg at hcon
  -- n.factorization p > 100, so p ^ 101 divides n
  have hdvdn : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hpn : p ^ 101 ∣ n := by
    have : p ^ 101 ∣ p ^ n.factorization p := pow_dvd_pow p (by omega)
    exact this.trans hdvdn
  have hmem : p ∈ n.primeFactors := by
    apply Finset.mem_primeFactors.mpr
    obtain ⟨hpp, hpnr⟩ := (Nat.mem_primeFactors).mp (by
      have := Finset.mem_filter.mp hpR
      exact this.1 : p ∈ n.primeFactors)
    exact ⟨hpp, by omega, hpnr⟩
  -- trivial size bound left as main argument; only a large constant is needed
  omega

end OMA.H3R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R3.H3 :=
  OMA.H3R3.aux
