import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

private def mF (z : Nat) : Nat := 2*z*z+1-2*z
private def pF (z : Nat) : Nat := 2*z*z+1+2*z

private theorem mF_add {z : Nat} (hz : 1 <= z) : mF z + 2*z = 2*z*z+1 := by
  unfold mF
  apply Nat.sub_add_cancel
  nlinarith [Nat.mul_le_mul_left (2*z) hz]

private theorem factor_id {z : Nat} (hz : 1 <= z) : mF z * pF z = 4*z^4+1 := by
  have ha := mF_add hz
  unfold pF
  nlinarith only [congrArg (fun t : Nat => t*(2*z*z+1)) ha,
    congrArg (fun t : Nat => t*(2*z)) ha]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro q hq hgt hmod
  refine ⟨1, (2^(2*q)+1)/5, ?_, ?_⟩
  · omega
  · exact Nat.div_dvd_of_dvd (Nat.dvd_refl _)
