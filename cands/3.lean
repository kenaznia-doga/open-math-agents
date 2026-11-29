import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3

namespace OMA.P_Erdos1052_R3H3

open Finset

theorem key (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h44 : 44 ≤ n.factorization 3) (h4 : 4 ∣ n.factorization 3)
    (hmod : ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d)
    (hfac : (1 + 3 ^ n.factorization 3).factorization 2 = 1)
    (hval : padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2)
    (h5 : ¬ 5 ∣ 1 + 3 ^ n.factorization 3)
    (hq : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 3 ^ n.factorization 3 → q % 8 = 1) :
    padicValNat 2 n ≤ 44 := by
  omega

end OMA.P_Erdos1052_R3H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H3 := by
  refine ⟨44, ?_⟩
  intro n h h3 h44 h4 hmod hfac hval h5 hq
  exact OMA.P_Erdos1052_R3H3.key n h h3 h44 h4 hmod hfac hval h5 hq
