import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H1
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcop hdvd
  -- F * Q ∣ c * P with P squarefree and coprime to c.
  -- First: gcd F Q squared divides c.
  have hsq : (Nat.gcd F Q) ^ 2 ∣ c := by
    -- gcd F Q divides F and Q, hence its square divides F * Q, hence c * P.
    have h1 : Nat.gcd F Q ∣ F := Nat.gcd_dvd_left F Q
    have h2 : Nat.gcd F Q ∣ Q := Nat.gcd_dvd_right F Q
    have hsq_dvd : (Nat.gcd F Q) ^ 2 ∣ F * Q := by
      rw [pow_two]
      exact mul_dvd_mul h1 h2
    have hsq_cP : (Nat.gcd F Q) ^ 2 ∣ c * P := hsq_dvd.trans hdvd
    -- Since gcd F Q is coprime to P (as gcd F Q divides Q... actually need coprimality of gcd with P)
    -- We know c.Coprime P. Need (gcd F Q) coprime to P.
    -- gcd F Q divides Q, but Q need not be coprime to P. Hmm.
    -- However we can use: gcd F Q divides F*Q? No.
    -- Alternative: gcd F Q divides F*Q, and (gcd F Q)^2 divides F*Q.
    -- We need to conclude (gcd F Q)^2 | c from (gcd F Q)^2 | c*P and gcd coprime P.
    -- gcd F Q may share primes with P. But P is squarefree.
    -- Key: since P squarefree, gcd(g, P) is squarefree and divides P.
    -- We have g^2 | c*P. Let g = g1*g2 with g1 | c-part... 
    -- Simpler: use that g^2 | c*P and g^2 = (gcd F Q)^2.
    -- We show: for the prime power, use that P squarefree means p^2 ∤ P.
    -- Use Nat.Prime.dvd_of_dvd_pow style via factorization.
    -- Use: if k^2 | c*P and P squarefree, then k^2 | c * gcd stuff... 
    -- Actually: k^2 | c*P. Write P = P1 * P2 where P1 = gcd(P, k^2)... 
    -- Cleaner: k^2 | c*P, and every prime p | P appears to power 1 in P.
    -- For p^e || k^2, need p^e | c*P. If p | P then p^e | c*P with p^e, p|P once.
    -- Since p^e | c*P and P squarefree, p^(e-1) | c (if e≥1 and p|P) or p^e | c.
    -- In all cases p^e | c? No: if e=1 and p|P, p might not divide c.
    -- Wait but k^2 | c*P means k^2 | c*P. We want k^2 | c.
    -- Counterexample: k=2, c=1, P=4? P not squarefree. P=2, c*P=2, k^2=4 ∤ 2. OK.
    -- k=2, c=2, P=2: c*P=4, k^2=4|4, k^2=4|c=2? No! 4∤2.
    -- But c.Coprime P: c=2, P=2 not coprime. Good.
    -- So coprimality saves us. k^2 | c*P, gcd(k, P) ... 
    -- Since c.Coprime P, and k^2 | c*P: use that gcd(k, P) is coprime to c? Not directly.
    -- Let's use: k^2 | c*P. Let d = gcd(k, P). Then d | P, d | k. d^2 | k^2 | c*P.
    -- d^2 | P (since d|P, P squarefree, d squarefree, d^2 | P implies d=1).
    -- So gcd(k,P)=1. Then k^2 coprime to P? k coprime P, so k^2 coprime P.
    -- Then k^2 | c*P and coprime(k^2, P) implies k^2 | c. 
    have hd : Nat.Coprime (Nat.gcd F Q) P := by
      -- gcd F Q divides Q. Need gcd F Q coprime P? Not necessarily.
      -- Actually we need gcd(k, P) = 1 where k = gcd F Q.
      -- k | P? No. Let's prove gcd(k, P) = 1 via squarefree.
      -- d = gcd(k, P) divides P. d^2 | k^2 | c*P. d | P, d squarefree (divides P squarefree).
      -- d^2 | c*P and d | P: d^2 | c*P. Since d | P and P squarefree, d squarefree.
      -- d^2 | P? d | P and d squarefree means d^2 | P iff... no, d^2 | P only if d=1 since P squarefree.
      -- Actually d^2 | P would need d=1. But d^2 | c*P, not P.
      -- Hmm, need: d^2 | c*P, d | P, gcd(c,P)=1. d | P so gcd(d,c)=1 (since gcd(c,P)=1).
      -- d^2 | c*P, gcd(d^2, c)=1, so d^2 | P. Then d=1 (P squarefree). 
      haveI := hP
      rw [Nat.coprime_comm]
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      -- gcd(k, P) > 1
      have hd1 : Nat.gcd (Nat.gcd F Q) P ≠ 1 := hne
      -- Let d = gcd(k, P)
      set d := Nat.gcd (Nat.gcd F Q) P with hd_def
      have hdP : d ∣ P := Nat.gcd_dvd_right _ _
      have hdk : d ∣ Nat.gcd F Q := Nat.gcd_dvd_left _ _
      have hdk2 : d ^ 2 ∣ (Nat.gcd F Q) ^ 2 := pow_dvd_pow_of_dvd hdk 2
      have hdcP : d ^ 2 ∣ c * P := hdk2.trans hsq_cP
      have hdcop : Nat.Coprime (d ^ 2) c := by
        have : Nat.Coprime d c := (Nat.Coprime.coprime_dvd_right hdP hcop.symm).symm
        exact this.pow_left 2
      have hdP2 : d ^ 2 ∣ P := hdcop.dvd_of_dvd_mul_right hdcP
      -- d^2 | P and P squarefree implies d = 1
      have hd1' : d = 1 := by
        have := hP d hdP2
        -- Squarefree P: d^2 | P -> d = 1. Via: Squarefree means no square > 1 divides.
        -- hP : Squarefree P, hdP2 : d^2 | P. Squarefree.dvd_of_dvd_pow? 
        -- Actually Squarefree P means for any a, a^2 | P -> a = 1? Not exactly, a^2 | P -> a | P and a squarefree...
        -- Use: Squarefree means IsUnit of gcd... 
        -- hP : Squarefree P. If d^2 | P then d = 1.
        -- Squarefree.dvd_of_dvd_pow? Let's use: Squarefree P -> P ≠ 0 -> ...
        -- Actually: hP.squarefree, d^2 | P. Then d | P and d is such that d^2 | P.
        -- Since P squarefree, d^2 | P implies d = 1 (as d^2 | P and P squarefree means d^2 = 1).
        -- Use Nat.Squarefree: Squarefree n <-> ∀ a, a^2 ∣ n -> a = 1? Let me check.
        -- In Mathlib: Squarefree n means ∀ a, a * a ∣ n -> IsUnit a. For Nat, IsUnit a <-> a = 1.
        have h := hP d
        simp only [pow_two] at hdP2
        have := h hdP2
        simpa using this
      exact hd1 hd1'
    have hcop2 : Nat.Coprime ((Nat.gcd F Q) ^ 2) P := hd.pow_left 2
    exact hcop2.dvd_of_dvd_mul_right hsq_cP
  refine ⟨hsq, ?_⟩
  -- Second: for all d, d^2 | F -> d | c.
  intro d hd2
  -- d^2 | F, so d^2 | F * Q = ... wait need d | c.
  -- d^2 | F, so d | F. Also d^2 | F * Q (since d^2 | F). 
  -- We have F * Q | c * P, so d^2 | c * P.
  have hd2cP : d ^ 2 ∣ c * P := hd2.trans hdvd
  -- Need d | c. Use similar argument: gcd(d, P) = 1.
  have hdcop : Nat.Coprime d P := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    set g := Nat.gcd d P with hg_def
    have hgP : g ∣ P := Nat.gcd_dvd_right _ _
    have hgd : g ∣ d := Nat.gcd_dvd_left _ _
    have hgd2 : g ^ 2 ∣ d ^ 2 := pow_dvd_pow_of_dvd hgd 2
    have hgcP : g ^ 2 ∣ c * P := hgd2.trans hd2cP
    have hgc : Nat.Coprime (g ^ 2) c := by
      have : Nat.Coprime g c := (Nat.Coprime.coprime_dvd_right hgP hcop.symm).symm
      exact this.pow_left 2
    have hgP2 : g ^ 2 ∣ P := hgc.dvd_of_dvd_mul_right hgcP
    have hg1 : g = 1 := by
      have h := hP g
      simp only [pow_two] at hgP2
      have := h hgP2
      simpa using this
    exact hne hg1
  exact hdcop.dvd_of_dvd_mul_right hd2cP
