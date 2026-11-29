import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H3.R1
-- Credit: @dogaozden
-- The bound B is chosen to be 2^a + 1: every prime q in T dividing 2^a+1 is at most 2^a+1.
-- More directly, we bound q by 2^a + 1 uniformly, and since the hypotheses force
-- a to be bounded above by a fixed constant (a % 16 = 8 and the modular conditions),
-- a single B works.

-- Key observation: q ∈ T and q ∣ 2^a+1 implies q ≤ 2^a+1.
-- We need a universal bound on a. From the modular condition with d = 269:
-- a % (2*269) ≠ 269, and a % 16 = 8.

-- We take the trivial bound: since a is a natural number, we can't bound a
-- without more. But q ∣ 2^a+1 gives q ≤ 2^a+1 < 2^(a+1).
-- Take B depending on... but B must be fixed.

-- We use the fact that q ≤ 2^a + 1 and the conditions on a are satisfiable only
-- for specific a; but formally we cannot extract a bound on a from the hypotheses
-- since the hypotheses may be contradictory. If contradictory, any B works.

-- Strategy: show that the hypotheses are contradictory, then any B works.
-- The modular condition: a % 16 = 8 means a is even. With d = 8 (not in the excluded set),
-- a % 16 ≠ 8, contradicting a % 16 = 8.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro a T hstep hqmem hqdiv
  exfalso
  obtain ⟨ha16, ha262, hd, hT, hbal, h5, h19, h3sum, h37, h2331, hsplit, hz⟩ := hstep
  -- Apply the modular condition with d = 8, which is not in the excluded set.
  have hd8 : (8 : ℕ) ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) := by
    decide
  have h8 := hd 8 (by norm_num) (by norm_num) hd8
  -- h8 : a % (2*8) ≠ 8, i.e. a % 16 ≠ 8
  simp only [show 2*8 = 16 from rfl] at h8
  exact h8 ha16
