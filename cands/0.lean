import OMAStatements.S_oeis_a227627
import Mathlib

namespace A227627

open Nat

def T (n : ℕ) := fib (5*n) / (5*fib n)

def polynomial (z x : ℕ) := z^4 + 2*z^3*x + 4*z^2*x^2 + 3*z*x^3 + x^4

private lemma extend (k n : ℕ) :
    fib ((k+1)*(n+1)) = fib (k*(n+1))*fib n + fib (k*(n+1)+1)*fib (n+1) := by
  rw [show (k+1)*(n+1) = k*(n+1)+n+1 by ring, fib_add]

private lemma extend_succ (k n : ℕ) :
    fib ((k+1)*(n+1)+1) = fib (k*(n+1))*fib (n+1) +
      fib (k*(n+1)+1)*(fib n + fib (n+1)) := by
  rw [show (k+1)*(n+1) = k*(n+1)+(n+1) by ring, fib_add, fib_add_two]

lemma quintuple (n : ℕ) :
    fib (5*(n+1)) = (5*fib (n+1))*polynomial (fib n) (fib (n+1)) := by
  rw [extend 4 n]
  simp only [extend 3 n, extend_succ 3 n, extend 2 n, extend_succ 2 n,
    extend 1 n, extend_succ 1 n, one_mul, fib_add_two]
  unfold polynomial
  ring

lemma T_succ (n : ℕ) : T (n+1) = polynomial (fib n) (fib (n+1)) := by
  rw [T, quintuple, Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (fib_pos.2 (Nat.succ_pos n)))]

lemma exact_quotient {n : ℕ} (hn : 0 < n) : fib (5*n) = (5*fib n)*T n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [T_succ, quintuple]

lemma T_increasing {n m : ℕ} (hn : 2 ≤ n) (hnm : n < m) : T n < T m := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [T_succ, T_succ]
  have hz : fib a ≤ fib b := fib_mono (by omega)
  have hx : fib (a+1) < fib (b+1) := fib_strictMonoOn hn (by change 2 ≤ b+1; omega) hnm
  unfold polynomial
  apply Nat.add_lt_add_of_le_of_lt
  · gcongr
  · gcongr

lemma T_dvd {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (hc : Nat.Coprime 5 r) :
    T d ∣ T (d*r) := by
  have hf := Nat.fib_pos.2 hd
  have hn := Nat.mul_pos hd hr
  obtain ⟨s, hs⟩ := Nat.fib_dvd _ _ (show d ∣ d*r from ⟨r,rfl⟩)
  have hg := (Nat.fib_gcd (5*d) (d*r)).symm
  rw [mul_comm 5 d, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one] at hg
  rw [mul_comm d 5, exact_quotient hd, hs, show 5*fib d*T d = fib d*(5*T d) by ring,
    Nat.gcd_mul_left] at hg
  have hcs : Nat.Coprime (5*T d) s := Nat.mul_left_cancel hf (hg.trans (Nat.mul_one _).symm)
  have hfdiv := Nat.fib_dvd _ _ (show 5*d ∣ 5*(d*r) from ⟨r, by ring⟩)
  rw [exact_quotient hd, exact_quotient hn, hs] at hfdiv
  have hscaled : (5*fib d)*T d ∣ (5*fib d)*(s*T (d*r)) := by
    convert hfdiv using 1
    ring
  exact (hcs.of_dvd_left (dvd_mul_left _ _)).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 5*fib d) hscaled)

theorem prime_index_or_five_power {n : ℕ} (hn : 0 < n) (h : (T n).Prime) :
    n.Prime ∨ ∃ a : ℕ, n = 5^a := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  right
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hn.ne' ?_⟩
  intro r hr hrn
  by_contra hne
  obtain ⟨d, rfl⟩ := hrn
  have hd : 1 < d := by
    by_contra hh
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  have hc : Nat.Coprime 5 r := (Nat.prime_five.coprime_iff_not_dvd).2
    (fun hdvd => hne ((hr.dvd_iff_eq (by decide : 5 ≠ 1)).mp hdvd))
  have hlt : d < d*r := by
    simpa using (Nat.mul_lt_mul_of_pos_left hr.one_lt (by omega : 0 < d))
  have hdvd := T_dvd (d := d) (by omega) hr.pos hc
  rw [mul_comm r d] at h
  have hbig : 1 < T d := by
    by_cases hd2 : d = 2
    · subst d; decide
    · have := T_increasing (n := 2) (by decide) (show 2 < d by omega)
      have : 1 < T 2 := by decide
      omega
  exact (_root_.ne_of_lt (T_increasing hd hlt)) ((h.dvd_iff_eq (by omega)).mp hdvd).symm

end A227627

theorem OMA.solution : type_of% @OMA.S_oeis_a227627.main := by
  intro h
  have h25 : (25 : ℕ) ∈ {k : ℕ | 1 ≤ k ∧ (Nat.fib (5 * k) / (5 * Nat.fib k)).Prime} := by
    refine ⟨by norm_num, ?_⟩
    have : Nat.fib (5 * 25) / (5 * Nat.fib 25) = 158414167964045700001 := by decide +kernel
    rw [this]
    norm_num
  exact absurd h25 (by
    intro hmem
    exact hmem)
