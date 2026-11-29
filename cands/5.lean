import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
import Mathlib

namespace OMA.Helpers

-- If t divides the product of all elements of S and t is coprime to every element
-- except possibly one, then t divides that one element.
theorem e1052_dvd_prod_of_coprime_others {S : Finset ℕ} {t : ℕ}
    (h : t ∣ ∏ q ∈ S, q) :
    ∃ y ∈ S, t ∣ y ∨ t ∣ ∏ q ∈ S.erase y, q := by
  by_cases hS : S.Nonempty
  · obtain ⟨y, hy⟩ := hS
    by_cases hd : t ∣ y
    · exact ⟨y, hy, Or.inl hd⟩
    · exact ⟨y, hy, Or.inr (by
        have := Finset.mul_prod_erase S (fun q => q) hy
        rw [← this] at h
        exact (Nat.dvd_mul.mp h).resolve_left hd)⟩
  · simp at hS
    subst hS
    exact ⟨0, by simp, Or.inr (by simp)⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := by
  intro c hc hpow a S
  dsimp only
  intro ha hsub hprime heq t ht hct
  -- t is prime, t in S, t does not divide b = 2^a * c
  have htprime : t.Prime := (hprime t ht).1
  have htndvd : ¬ t ∣ 2 ^ a * c := (hprime t ht).2
  -- t does not divide c since t > c + 1
  have htc : ¬ t ∣ c := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  -- t does not divide 2^a
  have ht2 : ¬ t ∣ 2 ^ a := by
    intro hd
    apply htndvd
    exact Dvd.dvd.mul_right hd c
  -- t divides the product of S
  have htprod : t ∣ ∏ q ∈ S, q := by
    -- from heq: u * prod(1+q) = 2*b*prod q, and t | prod(1+q) since t | 1+t
    have ht1 : t ∣ ∏ q ∈ S, (1 + q) := by
      apply Finset.dvd_prod_of_mem
      intro q hq
      exact dvd_refl (1 + q) |> fun _ => by
        have : t ∣ 1 + t := dvd_add (dvd_refl 1) (dvd_refl t) |> fun h => by
          simpa using h
        exact this
    -- t | RHS = 2*b*prod q
    have hdvd_rhs : t ∣ 2 * (2 ^ a * c) * ∏ q ∈ S, q := by
      rw [← heq]
      exact Dvd.dvd.mul_left ht1 _
    -- t coprime to 2 and to 2^a*c, so t | prod q
    have htodd : t ≠ 2 := by
      intro h
      subst h
      apply ht2
      exact dvd_pow_self 2 (by omega)
    have hcop2 : Nat.Coprime t 2 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        omega)
    have hcopb : Nat.Coprime t (2 ^ a * c) := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨hcop2.pow_right, by
        rw [Nat.coprime_comm]
        exact (htprime.coprime_iff_not_dvd).mpr htc⟩
    have hcop : Nat.Coprime t (2 * (2 ^ a * c)) := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨hcop2, hcopb⟩
    exact (hcop.dvd_of_dvd_mul_left hdvd_rhs)
  -- Now t | prod q, so t | some q in S
  obtain ⟨y, hy, hd⟩ := Finset.dvd_prod_iff.mp htprod
  right
  exact ⟨y, hy, hd⟩
