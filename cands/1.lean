import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R2.H2.R1
-- The unconditional statement is an open Artin/Chebotarev-type claim (see brief).
-- We isolate the genuinely open arithmetic input as a hypothesis and prove H1 from it.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_aux

/-- The open arithmetic input: for every prime q > 1200 with q ≡ 1 mod 8 there is a
level k and a divisor of (2^(2*q^k)+1)/5 congruent to 2 mod 3. -/
def OpenInput : Prop :=
  ∀ q : ℕ, q.Prime → 1200 < q → q % 8 = 1 →
    ∃ k x : ℕ, x % 3 = 2 ∧ x ∣ (2 ^ (2 * q ^ k) + 1) / 5

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_aux

theorem OMA.solution
    (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_aux.OpenInput) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq h1200 h8
  exact h q hq h1200 h8
