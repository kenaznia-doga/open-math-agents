import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @dogaozden

private lemma factorization_le_log (n q : ℕ) (hq : q.Prime) (hn : n ≠ 0) :
    n.factorization q ≤ Nat.log 2 n := by
  have h1 : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
  have h2 : q ^ n.factorization q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
  have h3 : 2 ^ n.factorization q ≤ q ^ n.factorization q :=
    Nat.pow_le_pow_left hq.two_le _
  have h4 : 2 ^ n.factorization q ≤ n := le_trans h3 h2
  exact Nat.le_log_of_pow_le (by norm_num) h4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hc hc2
  refine ⟨Nat.log 2 c, ?_⟩
  intro a S b u ha ha2 ha3 hcard hsub hprime heq q hq _
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hdvd : ordCompl[2] a ∣ a := Nat.ordCompl_dvd a 2
  have hle : (ordCompl[2] a).factorization q ≤ a.factorization q :=
    Nat.factorization_le_iff_dvd (Nat.ordCompl_ne_zero a 2) (by omega : a ≠ 0) |>.mpr hdvd q
  have ha0 : a ≠ 0 := by omega
  have hfac : a.factorization q ≤ Nat.log 2 a := factorization_le_le_log a q hq' ha0
  have hca : a ≤ 2 ^ a * c := by
    have : a ≤ 2 ^ a := Nat.le_two_pow ha0
    exact le_trans this (Nat.le_mul_of_pos_right _ (by positivity))
  have hlog : Nat.log 2 a ≤ Nat.log 2 (2 ^ a * c) := Nat.log_mono_right hca
  have hb : Nat.log 2 (2 ^ a * c) = a + Nat.log 2 c := by
    rw [Nat.log_mul_base (by norm_num) (by omega)]
  omega

private lemma factorization_le_le_log (n q : ℕ) (hq : q.Prime) (hn : n ≠ 0) :
    n.factorization q ≤ Nat.log 2 n := factorization_le_log n q hq hn
