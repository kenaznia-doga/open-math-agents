import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2
import Mathlib

namespace Scratch396R3H2R1H2R2H1

open Finset

theorem h1_prefix :
    ∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
      L ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  intro p n L hp hn hdvd
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · exact Nat.zero_le _
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hpL_le : p ^ L ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hL_lt_pow : L < p ^ L := Nat.lt_pow_self hp1
  have hL_le_n : L ≤ n := by
    have : p ^ L ≤ n + 1 := hpL_le
    have h2 : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
    have h3 : L < 2 ^ L := Nat.lt_pow_self (by norm_num) L
    omega
  have hlog_ge : L ≤ Nat.log p (2 * n) := by
    rw [Nat.le_log_iff_pow_le hp1 (by omega)]
    have : p ^ L ≤ n + 1 := hpL_le
    have h2 : 2 ^ L ≤ p ^ L := Nat.pow_le_pow_left hp2 L
    have h3 : L < 2 ^ L := Nat.lt_pow_self (by norm_num) L
    nlinarith [Nat.one_le_pow L p hp.pos]
  have hsub : Ico 1 (L + 1) ⊆
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [mem_Ico] at hj
    have hj1 : 1 ≤ j := hj.1
    have hjL : j ≤ L := Nat.lt_succ_iff.mp hj.2
    have hj_dvd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
    obtain ⟨q, hq⟩ := hj_dvd
    have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
    have hq_pos : 0 < q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hn_eq : n = (p ^ j - 1) + p ^ j * (q - 1) := by
      have hq' : p ^ j * q = p ^ j + p ^ j * (q - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hq_pos]
        ring
      omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hpj_ge2 : 2 ≤ p ^ j :=
      le_trans hp2 (le_trans (by simp) (Nat.pow_le_pow_right hp.pos hj1))
    rw [mem_filter, mem_Icc]
    refine ⟨⟨hj1, by omega⟩, ?_⟩
    rw [hmod]
    omega
  calc
    L = (Ico 1 (L + 1)).card := by simp
    _ ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card :=
      Finset.card_le_card hsub

end Scratch396R3H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2.H1 :=
  Scratch396R3H2R1H2R2H1.h1_prefix
