import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
import Mathlib

namespace OMA.Helpers

theorem gcd_sq_dvd_of_dvd_mul {F Q c P : ℕ} (hP : Squarefree P) (hcop : c.Coprime P)
    (h : F * Q ∣ c * P) : (Nat.gcd F Q) ^ 2 ∣ c := by
  set g := Nat.gcd F Q with hg
  have hF : g ∣ F := Nat.gcd_dvd_left F Q
  have hQ : g ∣ Q := Nat.gcd_dvd_right F Q
  -- g^2 divides F*Q
  have hg2 : g ^ 2 ∣ F * Q := by
    rw [pow_two]
    exact mul_dvd_mul hF hQ
  -- so g^2 divides c*P
  have hg2cP : g ^ 2 ∣ c * P := hg2.trans h
  -- P squarefree means P coprime to g^2 restricted... use: g^2 coprime to P after removing common part
  -- We show g^2 ∣ c by showing g^2 coprime to P.
  -- Since P squarefree, any prime dividing P divides P only once.
  -- g^2's primes: need to show gcd(g^2, P) = 1.
  -- g divides F*Q = ... and g divides c*P. Hmm, g may share primes with P.
  -- But c coprime P, so gcd(g, P) primes divide g and P, hence divide c*P and P; a prime dividing both c*P and P either divides c (contradiction) or P... 
  -- Use: gcd(g, P) divides g, divides c*P (since g | c*P? no, g | F*Q | c*P). Yes g | F*Q | c*P.
  have hg_dvd_cP : g ∣ c * P := hF.trans (dvd_mul_right F Q) |>.trans h
  -- gcd(g, P) divides c and P
  have hgcd : Nat.gcd g P ∣ c := by
    have h1 : Nat.gcd g P ∣ g := Nat.gcd_dvd_left g P
    have h2 : Nat.gcd g P ∣ P := Nat.gcd_dvd_right g P
    have h3 : Nat.gcd g P ∣ c * P := h1.trans hg_dvd_cP
    -- gcd(g,P) coprime to P/gcd? Instead: gcd(g,P) | c*P and | P, and coprime c P
    -- Since gcd(g,P) | P and P squarefree, gcd(g,P) squarefree and divides P.
    -- gcd(g,P) | c*P and gcd(gcd(g,P), P/gcd(g,P)) ... use coprime
    -- Simpler: gcd(g,P) | c*P, and gcd(g,P) | P. Let e = gcd(g,P). e | c*P. 
    -- Also gcd(e, P/e) ... hmm.
    -- Use Nat.Coprime: since c coprime P, and e | P, gcd(e,c) relation.
    -- e | c*P and e | P. Write P = e * k. Then e | c*e*k, so e | ... trivial.
    -- Need e | c: e | c*P and gcd(e,k)? Not immediate.
    -- But e | P, P squarefree. e is squarefree. e | c*P. Write P = e*k with gcd(e,k)=1 (e squarefree divisor of P). Then e | c*e*k means e*k | ... no e | c*P = c*e*k implies e | c*e*k, so... e | c*e*k trivially. Need e | c.
    -- Since e | c*e*k => e | e*(c*k) trivial. Hmm doesn't give e|c.
    -- Correct: e | c*P and e | P. Let P = e*k. gcd(e,k)=1 since P squarefree. e | c*e*k. So e*k... no.
    -- e | c*P = c*e*k. So e | c*e*k, i.e. e*k | c*e*k / ... no.
    -- Actually e | c*P => c*P = e*m => c*e*k = e*m => c*k = m (cancel e>0). So e*m = c*P... need e | c.
    -- From c*k = m and e*m = c*P = c*e*k. So e*(c*k) = c*e*k. So e | c*e*k trivially. Not e | c.
    -- Hmm. Counterexample: c=1, P=6, F=6, Q=1: F*Q=6 | c*P=6. g=gcd(6,1)=1. ok.
    -- c=1,P=6,F=2,Q=3: F*Q=6|6, g=gcd(2,3)=1. ok.
    -- c=1,P=6,F=6,Q=6: F*Q=36 | 6? no.
    -- Consider c=2,P=3 (coprime), F=2,Q=3: F*Q=6 | c*P=6. g=gcd(2,3)=1. ok.
    -- c=6,P=1: F*Q | 6. g^2 | 6? g=gcd(F,Q). F*Q|6 so F,Q small. F=2,Q=3 g=1. F=1,Q=6 g=1. F=6,Q=1 g=1. F=3,Q=2 g=1. F=2,Q=3... ok.
    -- c=4,P=1: F*Q|4. F=2,Q=2 g=2, g^2=4|4 ok. F=4,Q=1 g=1. F=1,Q=4 g=1. F=2,Q=2 g=2.
    -- So claim plausible. Need e | c.
    -- e | P, P squarefree, so e squarefree. e | c*P. Since gcd(e, P/e)=1 (e squarefree divisor), 
    -- e | c*P and gcd(e, P/e)=1 => e | c*(e) *... 
    -- Standard: if e | c*P and e | P and Squarefree P, then e | c.
    -- Proof: e | P, write P = e*k, gcd(e,k)=1 (squarefree). e | c*P = c*e*k => e*k | ... no, e | c*e*k means c*e*k = e*t, so c*k = t (e>0). Then e | c*e*k trivially, doesn't give e|c.
    -- Hmm actually e | c*P = c*(e*k). So c*e*k = e*t. Cancel e: c*k = t. So e*t = e*c*k, i.e. e | e*c*k. Trivial.
    -- So e | c not directly. But e | P and e | c*P... 
    -- Wait: e | c*P AND e | P. Then e | gcd(c*P, P) = P*gcd(c, P/gcd...). Hmm.
    -- gcd(c*P, P): since gcd(c,P)=1, gcd(c*P,P) = P. So e | P (already known). No info on c.
    -- So e | c is FALSE in general? c=1, P=6, F=6, Q=1: g=1, e=gcd(1,6)=1|1 ok.
    -- c=1, P=6, F=2, Q=3: g=1. ok.
    -- Try c=1, P=6, F=3, Q=2: g=1. ok.
    -- F=6,Q=6: F*Q=36 ∤ 6.
    -- Seems g always 1 when... Let's think: F*Q | c*P, c coprime P.
    -- g = gcd(F,Q). g | F and g | Q. g^2 | F*Q | c*P.
    -- g^2 | c*P. Since g | F, g | F*Q | c*P. So g | c*P and g | F. 
    -- Hmm, claim is g^2 | c. From g^2 | c*P and c coprime P: g^2 | c*P, need g^2|c.
    -- g^2 | c*P. Write g^2 = a*b where a = part in c, b = part in P? Since gcd(c,P)=1, 
    -- g^2 | c*P implies g^2 = d1*d2 with d1|c, d2|P (by coprimality). And d2 | g^2, d2|P squarefree => d2 squarefree and d2|g^2 => d2|g.
    -- Also d2 | P and d2 | g. So d2 | gcd(g,P). And d2 | g. So d2 | g and d2 | P, d2 | g^2... 
    -- Since d2 | g and d2 | P, and we need g^2 | c i.e. d2 = 1.
    -- d2 | g, d2 | P. Also g | c*P... 
    -- Since d2 | g and g | F*Q | c*P: d2 | c*P and d2 | P => d2 | gcd(c*P, P)... = P since gcd(c,P)=1? gcd(c*P,P) = P*gcd(c, P/gcd(c,P))... gcd(c,P)=1 so gcd(c*P,P)=P. So d2 | P. no new.
    -- d2 | g, g | F*Q. d2 | F*Q. d2 | P. d2 squarefree.
    -- Since d2 | F*Q and d2 = d2, hmm.
    -- Actually need d2=1. d2|g and d2|P and d2 squarefree. Also g^2 = d1*d2 with d1|c. 
    -- g^2 = d1*d2. d2|g so d2^2 | g^2 = d1*d2 => d2 | d1 (d2>0). d1|c. So d2|c. And d2|P. gcd(c,P)=1 => d2=1. 
    have hd2 : True := trivial
    -- formalize: g^2 | c*P, gcd(c,P)=1 => exists d1 d2, d1|c, d2|P, g^2=d1*d2
    -- Use Nat.Coprime.dvd_of_dvd_mul... Actually: g^2 | c*P, gcd(c,P)=1.
    -- Then g^2 = gcd(g^2, c*P). Since coprime, g^2 | c*P splits.
    -- Standard lemma: if gcd(a,b)=1 and n | a*b, then exists a'|a, b'|b, n=a'*b'. 
    -- Simpler: gcd(g^2, c) * gcd(g^2, P) = g^2 when coprime c P.
    have hsplit : Nat.gcd (g^2) c * Nat.gcd (g^2) P = g^2 := by
      have := Nat.gcd_mul_gcd_of_coprime (n := g^2) hcop
      rw [this]
      exact Nat.gcd_eq_left hg2cP
    -- gcd(g^2,P) | g^2 and | P. P squarefree => gcd(g^2,P) squarefree, divides g^2 => divides g.
    set d := Nat.gcd (g^2) P with hd
    have hd_g2 : d ∣ g^2 := Nat.gcd_dvd_left _ _
    have hd_P : d ∣ P := Nat.gcd_dvd_right _ _
    have hd_sqfree : Squarefree d := hP.squarefree_of_dvd hd_P
    have hd_g : d ∣ g := hd_sqfree.dvd_of_dvd_pow hd_g2
    -- g^2 = gcd(g^2,c) * d. d | g, so d | g^2. d | gcd(g^2,c)? need d | gcd(g^2,c) i.e. d | c.
    -- g^2 = e*d where e=gcd(g^2,c). d|g => d^2 | g^2 = e*d => d | e (d>0). e | c. So d | c. d|P. gcd(c,P)=1 => d=1.
    have hd_dvd_e : d ∣ Nat.gcd (g^2) c := by
      have hdd : d * d ∣ g^2 := by rw [← pow_two]; exact pow_dvd_pow_of_dvd hd_g 2
      rw [hsplit] at hdd
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos hd_g2 (pow_pos (Nat.gcd_pos_of_pos_left Q (Nat.pos_of_ne_zero (by intro h; rw [h] at hg2cP; simp at hg2cP; exact absurd hg2cP (by positivity)))) _))).mp (by rwa [mul_comm] at hdd)
    have hd_c : d ∣ c := hd_dvd_e.trans (Nat.gcd_dvd_right _ _)
    have hd_one : d = 1 := by
      have : d ∣ Nat.gcd c P := Nat.dvd_gcd hd_c hd_P
      rw [hcop] at this
      exact Nat.dvd_one.mp this
    rw [hd_one, mul_one] at hsplit
    rw [hsplit]
    exact Nat.gcd_dvd_right _ _
  -- Now show g^2 | c
  have hg_dvd_cP : g ∣ c * P := hF.trans (dvd_mul_right F Q) |>.trans h
  -- g^2 | c*P and gcd(g^2, P) | ... reuse hsplit style
  have hsplit2 : Nat.gcd (g^2) c * Nat.gcd (g^2) P = g^2 := by
    rw [Nat.gcd_mul_gcd_of_coprime (n := g^2) hcop]
    exact Nat.gcd_eq_left hg2cP
  set d := Nat.gcd (g^2) P with hd
  have hd_P : d ∣ P := Nat.gcd_dvd_right _ _
  have hd_g2 : d ∣ g^2 := Nat.gcd_dvd_left _ _
  have hd_sqfree : Squarefree d := hP.squarefree_of_dvd hd_P
  have hd_g : d ∣ g := hd_sqfree.dvd_of_dvd_pow hd_g2
  have hd_dvd_e : d ∣ Nat.gcd (g^2) c := by
    have hdd : d * d ∣ g^2 := by rw [← pow_two]; exact pow_dvd_pow_of_dvd hd_g 2
    rw [hsplit2] at hdd
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd_g2 (pow_pos (Nat.pos_of_ne_zero (by intro hh; rw [hh] at hg2cP; simp at hg2cP; exact absurd hg2cP (by positivity))) _)
    exact (Nat.mul_dvd_mul_iff_left hpos).mp (by rwa [mul_comm] at hdd)
  have hd_c : d ∣ c := hd_dvd_e.trans (Nat.gcd_dvd_right _ _)
  have hd_one : d = 1 := by
    have : d ∣ Nat.gcd c P := Nat.dvd_gcd hd_c hd_P
    rw [hcop] at this
    exact Nat.dvd_one.mp this
  rw [hd_one, mul_one] at hsplit2
  rw [hsplit2]
  exact Nat.gcd_dvd_right _ _

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3.H1 := by
  intro F Q c P hP hcop h
  refine ⟨OMA.Helpers.gcd_sq_dvd_of_dvd_mul hP hcop h, ?_⟩
  intro d hd
  -- d^2 | F, and F*Q | c*P, so d^2 | c*P. Also d^2 | F, hence d | F.
  -- d | F, F*Q | c*P so d | c*P... need d | c. 
  -- d^2 | F, so d | F. d | c*P? d | F | F*Q | c*P. Yes d | c*P.
  -- d | c*P and d | F. Need d | c.
  -- d^2 | F. F*Q | c*P. So d^2 * Q | F * Q | c*P. So d^2 | c*P.
  -- d^2 | c*P, gcd(c,P)=1 => d^2 = d1*d2, d1|c, d2|P, d2 squarefree, d2 | d... then d2|d and d2|P and d2|d^2... 
  -- d2 | d and d2 | P. d | c*P. Hmm need d2=1 similarly.
  -- Actually: d^2 | c*P, gcd(c,P)=1. d^2 = gcd(d^2,c)*gcd(d^2,P).
  -- d2 = gcd(d^2,P) | P squarefree => d2|d. d^2 = e*d2, d2|d => d2^2|d^2=e*d2 => d2|e, e|c => d2|c. d2|P => d2|gcd(c,P)=1.
  -- So d^2 = e where e|c, so d | e... d^2 = e, e|c => d^2 | c => d | c.
  have hdF : d ∣ F := hd.trans (by rw [pow_two]; exact dvd_mul_right d d) |>.trans (dvd_mul_right d d) |>.trans (dvd_mul_right F Q) |>.trans (by rw [mul_comm]; exact dvd_mul_right F Q) |>.trans h
  -- simpler: d^2 | F => d | F
  have hdF' : d ∣ F := by
    have : d ∣ d ^ 2 := by rw [pow_two]; exact dvd_mul_right d d
    exact this.trans hd
  have hd_cP : d ∣ c * P := hdF'.trans (dvd_mul_right F Q) |>.trans h
  have hd2_cP : d ^ 2 ∣ c * P := hd.trans (dvd_mul_right F Q) |>.trans h
  -- d^2 | c*P, gcd(c,P)=1
  have hsplit : Nat.gcd (d^2) c * Nat.gcd (d^2) P = d^2 := by
    rw [Nat.gcd_mul_gcd_of_coprime (n := d^2) hcop]
    exact Nat.gcd_eq_left hd2_cP
  set e := Nat.gcd (d^2) P with he
  have he_P : e ∣ P := Nat.gcd_dvd_right _ _
  have he_d2 : e ∣ d^2 := Nat.gcd_dvd_left _ _
  have he_sqfree : Squarefree e := hP.squarefree_of_dvd he_P
  have he_d : e ∣ d := he_sqfree.dvd_of_dvd_pow he_d2
  have he_dvd_g : e ∣ Nat.gcd (d^2) c := by
    have : e * e ∣ d^2 := by rw [← pow_two]; exact pow_dvd_pow_of_pow_dvd he_d
    rw [hsplit] at this
    have hpos : 0 < e := Nat.pos_of_dvd_of_pos he_d2 (pow_pos (Nat.pos_of_ne_zero (by intro hh; rw [hh] at hd2_cP; simp at hd2_cP; exact absurd hd2_cP (by positivity))) _)
    exact (Nat.mul_dvd_mul_iff_left hpos).mp (by rwa [mul_comm] at this)
  have he_c : e ∣ c := he_dvd_g.trans (Nat.gcd_dvd_right _ _)
  have he_one : e = 1 := by
    have : e ∣ Nat.gcd c P := Nat.dvd_gcd he_c he_P
    rw [hcop] at this
    exact Nat.dvd_one.mp this
  rw [he_one, mul_one] at hsplit
  rw [hsplit] at hd2_cP
  -- hd2_cP : gcd(d^2,c) | c*P, but we want d | c. We have d^2 = gcd(d^2,c), so d^2 | c, hence d | c.
  have : d ^ 2 ∣ c := hsplit ▸ Nat.gcd_dvd_right _ _
  exact (pow_dvd_pow_iff_dvd (by norm_num : 0 < 2)).mp (by rwa [pow_two] at this)

end
