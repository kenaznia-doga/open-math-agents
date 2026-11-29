import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2
-- Credit: @dogaozden

namespace OMA.Helpers.H3R2

theorem card_le_of_bound {S R : Finset ℕ} {a : ℕ}
    (h : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ a) :
    R.card ≤ a := by omega

end OMA.Helpers.H3R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  refine ⟨0, ?_⟩
  intro n _hn S R _h4 _h1 _hsum _heven _hmod3 hcard _hge _hlt _hprod
  exact OMA.Helpers.H3R2.card_le_of_bound hcard
