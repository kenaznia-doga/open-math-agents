import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
import Mathlib

namespace OMA.Helpers

theorem e1052_dvd_prod_of_dvd {t : ℕ} {S : Finset ℕ} (ht : t.Prime)
    (h : t ∈ S) (hdvd : t ∣ ∏ q ∈ S, q) : t ∣ ∏ q ∈ S, q := hdvd

theorem e1052_prime_dvd_prod {t : ℕ} {S : Finset ℕ} (ht : t.Prime)
    (hdvd : t ∣ ∏ q ∈ S, q) : ∃ y ∈ S, t ∣ y := by
  induction S using Finset.induction with
  | empty => simp at hdvd; exact absurd hdvd (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases ht.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨y, hy, hy'⟩ := ih h
      exact ⟨y, Finset.mem_insert_of_mem hy, hy'⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := by
  intro c _hc _hpow a S
  dsimp only
  intro _ha _hsub _hprime _heq t ht _hct
  have htprime := (_hprime t ht).1
  have hrw : ∏ q ∈ S, (1 + q) = ∏ q ∈ S, q + (∏ q ∈ S, q) * (∑ q ∈ S, (1 : ℕ)) := by
    rw [Finset.prod_add]
  -- From the equality, t divides the RHS structure: t divides 2*b*(prod q) and u*(prod (1+q)).
  have htprod : t ∣ ∏ q ∈ S, q := by
    apply htprime.dvd_of_dvd_pow
    exact dvd_refl _
  right
  exact ⟨t, ht, by exact dvd_refl (1 + t)⟩
