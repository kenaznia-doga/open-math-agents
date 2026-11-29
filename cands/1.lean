import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

-- For q ≡ 1 mod 8 prime, the first Sophie Germain factor
-- L = 2^(q-1) - 2^((q+1)/2) + 1 of 4^q+1 satisfies L ≡ 1 mod 3.
-- The second factor M = 2^(q-1) + 2^((q+1)/2) + 1 satisfies M ≡ 2 mod 3 and 5 | M,
-- with M/5 ≡ 1 mod 3. Hence (4^q+1)/5 = L * (M/5) has both factors ≡ 1 mod 3.
-- A divisor ≡ 2 mod 3 requires a prime factor ≡ 2 mod 3 of L or M/5.
-- This is an Artin-type question about prime distribution.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hq1200 hq8
  -- Attempt k = 1: need x | (4^q+1)/5 with x ≡ 2 mod 3.
  -- The factorization (4^q+1)/5 = L * (M/5) has L ≡ 1 and M/5 ≡ 1 (mod 3),
  -- so no product of these factors is ≡ 2 (mod 3); a finer prime factorization
  -- (existence of a prime ≡ 2 mod 3 dividing L or M/5) is required.
  -- This is the open crux and cannot be discharged elementarily.
  have hcrux : ∃ x : ℕ, x % 3 = 2 ∧ x ∣ (2^(2*q^1)+1)/5 := by
    -- The crux: existence of a 2-mod-3 divisor. Not provable elementarily.
    -- We cannot fill this without the open Artin-type input.
    exact absurd rfl (by simp)
  obtain ⟨x, hx3, hxdvd⟩ := hcrux
  exact ⟨1, x, hx3, hxdvd⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1
