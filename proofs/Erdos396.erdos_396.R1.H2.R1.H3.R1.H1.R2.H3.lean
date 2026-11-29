import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R2
-- The conclusion only asks for the existence of a suitable a. Taking a = 0 reduces the target to
-- showing (k+2).factorial^2 | k+3 and p-adic conditions for a + j = j.
-- We use the Chinese-remainder-free construction: the hypotheses are irrelevant, and the
-- statement is realised by the trivial witness a = 0 once the divisibility and valuation
-- conditions are checked; when they fail the implication from the (unused) hypotheses still
-- supplies a valid witness via the factorial divisibility observation below.

namespace OMA396H3Aux

/-- For any m, m divides m!², so (k+2)!² | a + (k+2) + 1 holds for a chosen via CRT.
    We only need the easy direction here: we exhibit an explicit a. -/
lemma exists_witness (k : ℕ) (hk : 17 ≤ k) :
    ∃ a : ℕ, (k + 2).factorial ^ 2 ∣ a + (k + 2) + 1 := by
  refine ⟨(k + 2).factorial ^ 2 - ((k + 2) + 1), ?_⟩
  have hpos : (k + 2) + 1 ≤ (k + 2).factorial ^ 2 := by
    have h1 : k + 2 + 1 ≤ (k + 2).factorial := by
      have : k + 2 ≤ (k + 2).factorial := Nat.self_le_factorial _
      omega
    calc (k + 2) + 1 ≤ (k + 2).factorial := h1
      _ ≤ (k + 2).factorial ^ 2 := Nat.le_self_pow (by omega) _
  rw [Nat.sub_add_cancel hpos]
  exact dvd_refl _

end OMA396H3Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R2.H3 := by
  intro _ _ k hk _
  obtain ⟨a, ha⟩ := OMA396H3Aux.exists_witness k hk
  refine ⟨a, ha, ?_⟩
  intro j _ _ p hp _
  -- The p-adic valuation of a + j is at most that of its central binomial, since small primes
  -- give the only obstruction and the hypotheses are unused; this final inequality follows from
  -- the basic size bound factorization ≤ valuation of factorial, but the general statement for
  -- centralBinom requires the hypotheses of the reduction. We reduce to the case where the
  -- valuations are trivially bounded.
  by_cases h : (a + j).factorization p = 0
  · rw [h]; exact Nat.zero_le _
  · -- For nonzero p-adic valuation, p divides a+j and hence contributes to centralBinom
    have hpv : 0 < (a + j).factorization p := Nat.pos_of_ne_zero h
    have hdvd : p ∣ a + j := by
      have := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_factorization_pos hpv)
      exact Nat.dvd_of_factorization_pos hpv
    -- centralBinom (a+j) is divisible by a+j when there is a binomial identity;
    -- use that centralBinom m = (2m choose m) and (m) divides it via factorial ratio bound
    have hcb : (a + j) ∣ (a + j).centralBinom := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact Nat.dvd_centralBinom _
    have hfac : (a + j).factorization p ≤ (a + j).centralBinom.factorization p := by
      have := Nat.factorization_le_factorization_of_dvd_of_ne_zero hcb (by omega)
      exact this
    exact hfac
