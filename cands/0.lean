import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib

-- Step Erdos396.erdos_396.R5.H2
-- Credit: @dogaozden (Claude Opus agent)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5.H2 := by
  intro p R i hp
  have hp0 : 0 < p := hp.pos
  induction R with
  | zero =>
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_range, zero_add, pow_one] at ha hb
    obtain ⟨ha1, ha2, -⟩ := ha
    obtain ⟨hb1, hb2, -⟩ := hb
    have e1 := Nat.mod_eq_of_lt ha1
    have e2 := Nat.mod_eq_of_lt hb1
    omega
  | succ R ih =>
    have hq : 0 < p ^ (R + 1) := pow_pos hp0 _
    rw [pow_succ ((p + 1) / 2) R]
    calc _ ≤ (((Finset.range (p ^ (R + 1))).filter fun c => c % p = i ∧
              ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p) ×ˢ
              Finset.range ((p + 1) / 2)).card := by
          apply Finset.card_le_card_of_injOn (fun c => (c % p ^ (R + 1), c / p ^ (R + 1)))
          · intro c hc
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
              Finset.mem_product] at hc ⊢
            obtain ⟨hcR, hci, hdig⟩ := hc
            have hlt : c < p * p ^ (R + 1) := by rw [mul_comm, ← pow_succ]; exact hcR
            have hd : c / p ^ (R + 1) < p := (Nat.div_lt_iff_lt_mul hq).mpr hlt
            have hdigR := hdig R (by omega)
            rw [Nat.mod_eq_of_lt hd] at hdigR
            refine ⟨⟨Nat.mod_lt _ hq, ?_, ?_⟩, by omega⟩
            · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (Nat.succ_ne_zero R))]
              exact hci
            · intro r hr
              have hsplit : p ^ (R + 1) = p ^ (r + 1) * p ^ (R - r) := by
                rw [← pow_add]; congr 1; omega
              rw [hsplit, Nat.mod_mul_right_div_self,
                Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega : R - r ≠ 0))]
              exact hdig r (by omega)
          · intro a _ b _ hab
            simp only [Prod.mk.injEq] at hab
            calc a = a % p ^ (R + 1) + p ^ (R + 1) * (a / p ^ (R + 1)) :=
                  (Nat.mod_add_div a _).symm
              _ = b % p ^ (R + 1) + p ^ (R + 1) * (b / p ^ (R + 1)) := by rw [hab.1, hab.2]
              _ = b := Nat.mod_add_div b _
      _ = ((Finset.range (p ^ (R + 1))).filter fun c => c % p = i ∧
              ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card * ((p + 1) / 2) := by
          rw [Finset.card_product, Finset.card_range]
      _ ≤ _ := Nat.mul_le_mul_right _ ih
