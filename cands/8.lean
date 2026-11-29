import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3
import Mathlib

namespace OMA.Helpers1052

theorem prime_dvd_prod_mem {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ ∏ x ∈ S, x) (hS : ∀ x ∈ S, x.Prime) : p ∈ S := by
  obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h
  have := (Nat.prime_dvd_prime_iff_eq hp (hS t ht)).mp hpt
  rw [this]; exact ht

end OMA.Helpers1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3.H2 := by
  intro c hc _hpow a S
  dsimp only
  intro ha hcard hsub hS hbal q hq p r hp hr hdiv hmin
  have hqS := hS q hq
  have hqprime : q.Prime := hqS.1
  have hqndvd : ¬ q ∣ 2 ^ a * c := hqS.2
  -- p and r divide 1 + q
  have hpq : p ∣ 1 + q := dvd_trans (dvd_mul_right p r) hdiv
  have hrq : r ∣ 1 + q := dvd_trans (dvd_mul_left r p) hdiv
  -- p, r are both greater than 2
  have hmin2 : 2 < min p r := lt_of_le_of_lt (le_max_left 2 c) hmin
  have hp2 : 2 < p := lt_of_lt_of_le hmin2 (min_le_left p r)
  have hr2 : 2 < r := lt_of_lt_of_le hmin2 (min_le_right p r)
  -- p, r are odd primes, hence odd
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hrodd : Odd r := hr.odd_of_ne_two (by omega)
  -- p and r are not in S: if p in S, p | b would follow from balance
  -- Key: from balance, every prime dividing b is not in S, and every prime in S divides u * prod(1+x)
  -- We show p ∈ S and r ∈ S using the balance equation.
  have hb_ne : 2 ^ a * c ≠ 0 := by
    have : c ≠ 0 := by rintro rfl; simp at hc
    positivity
  -- p divides LHS? No. Use: p | 1+q, so p | u * prod(1+x)? Not directly.
  -- Instead: p | 1+q means q ≡ -1 mod p. Then p | (1+q).
  -- We use the balance to show p ∈ S.
  -- Since p | 1 + q and q ∈ S, we have p | ∏_{x∈S}(1+x) ... no, only p | 1+q.
  -- Actually p | 1+q, so p | ∏_{x∈S}(1+x) (since q ∈ S).
  have hpdvprod : p ∣ ∏ x ∈ S, (1 + x) :=
    Finset.dvd_prod_of_mem (fun x => 1 + x) hq |>.trans' hpq |> fun h => h
  -- From balance: u * prod(1+x) = 2b * prod(x). So p | 2b * prod(x).
  have hp_dvd_rhs : p ∣ (2 * (2 ^ a * c)) * ∏ x ∈ S, x := by
    rw [← hbal]; exact dvd_mul_of_dvd_right hpdvprod _
  -- p is odd, so p ∤ 2
  have hp2' : p ≠ 2 := by omega
  have hpdvd2 : ¬ p ∣ 2 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
    omega
  -- p ∤ 2^a
  have hpndvd2a : ¬ p ∣ 2 ^ a := by
    intro h
    exact hpdvd2 (hp.dvd_of_dvd_pow h)
  -- p ∤ 2 * 2^a
  have hpndvd2a' : ¬ p ∣ 2 * 2 ^ a := by
    intro h
    rcases hp.dvd_mul.mp h with h' | h'
    · exact hpdvd2 h'
    · exact hpndvd2a h'
  -- p ∤ 2b = 2 * (2^a * c) unless p | c
  -- p | 2b * prod(x). Since p ∤ 2*2^a, either p | c or p | prod(x).
  have hpdvd : p ∣ c ∨ p ∣ ∏ x ∈ S, x := by
    have h2b : 2 * (2 ^ a * c) = (2 * 2 ^ a) * c := by ring
    rw [h2b] at hp_dvd_rhs
    rcases hp.dvd_mul.mp hp_dvd_rhs with h' | h'
    · rcases hp.dvd_mul.mp h' with h'' | h''
      · exact absurd h'' hpndvd2a'
      · exact Or.inl h''
    · exact Or.inr h'
  -- If p | c: then p ≤ c, contradicting max 2 c < min p r ≤ p
  have hpgtc : c < p := lt_of_le_of_lt (le_max_right 2 c) hmin |>.trans_le (min_le_left p r)
  have hpnc : ¬ p ∣ c := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < c) h
    omega
  have hpS : p ∈ S := by
    rcases hpdvd with h | h
    · exact absurd h hpnc
    · exact OMA.Helpers1052.prime_dvd_prod_mem hp h (fun x hx => (hS x hx).1)
  -- Similarly r ∈ S
  have hrdvprod : r ∣ ∏ x ∈ S, (1 + x) :=
    Finset.dvd_prod_of_mem (fun x => 1 + x) hq |>.trans' hrq |> fun h => h
  have hr_dvd_rhs : r ∣ (2 * (2 ^ a * c)) * ∏ x ∈ S, x := by
    rw [← hbal]; exact dvd_mul_of_dvd_right hrdvprod _
  have hr2' : r ≠ 2 := by omega
  have hrdvd2 : ¬ r ∣ 2 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
    omega
  have hrndvd2a : ¬ r ∣ 2 ^ a := by
    intro h
    exact hrdvd2 (hr.dvd_of_dvd_pow h)
  have hrndvd2a' : ¬ r ∣ 2 * 2 ^ a := by
    intro h
    rcases hr.dvd_mul.mp h with h' | h'
    · exact hrdvd2 h'
    · exact hrndvd2a h'
  have hrdvd : r ∣ c ∨ r ∣ ∏ x ∈ S, x := by
    have h2b : 2 * (2 ^ a * c) = (2 * 2 ^ a) * c := by ring
    rw [h2b] at hr_dvd_rhs
    rcases hr.dvd_mul.mp hr_dvd_rhs with h' | h'
    · rcases hr.dvd_mul.mp h' with h'' | h''
      · exact absurd h'' hrndvd2a'
      · exact Or.inl h''
    · exact Or.inr h'
  have hrgtc : c < r := lt_of_le_of_lt (le_max_right 2 c) hmin |>.trans_le (min_le_right p r)
  have hrnc : ¬ r ∣ c := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < c) h
    omega
  have hrS : r ∈ S := by
    rcases hrdvd with h | h
    · exact absurd h hrnc
    · exact OMA.Helpers1052.prime_dvd_prod_mem hr h (fun x hx => (hS x hx).1)
  -- Now conclude
  by_cases hpr : p = r
  · right
    refine ⟨hpr, ⟨hrS, hrq⟩, ?_⟩
    subst hpr
    -- 2 * p^2 | 1 + q since p^2 | 1+q and 1+q is odd (q odd prime, q > 2)
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hqndvd
      exact hqndvd (dvd_mul_of_dvd_left (by norm_num : 2 ∣ 2 ^ a) c)
    have hqodd : Odd q := hqprime.odd_of_ne_two hq2
    have h1q_odd : Odd (1 + q) := hqodd.add_odd odd_one
    -- p^2 | 1+q: since p | 1+q and p | 1+q, and p^2 | p*r = p^2
    have hp2dvd : p ^ 2 ∣ 1 + q := by
      have : p * p ∣ 1 + q := by rw [← pow_two]; exact hdiv
      exact this
    -- 2 * p^2 | 1+q: since p^2 | 1+q and 1+q is even (q odd)
    have h2dvd : 2 ∣ 1 + q := by
      obtain ⟨k, hk⟩ := hqodd
      exact ⟨k + 1, by omega⟩
    have hcop : Nat.Coprime 2 (p ^ 2) := by
      rw [Nat.coprime_pow_right_iff (by norm_num : 0 < 2)]
      exact (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    exact hcop.mul_dvd_of_dvd_of_dvd h2dvd hp2dvd
  · left
    exact ⟨hpr, ⟨hpS, hpq⟩, ⟨hrS, hrq⟩⟩
