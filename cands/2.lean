import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2
-- Credit: @dogaozden

namespace OMA.Helpers

lemma card_le_sum_factorization_two (n : ℕ) :
    ∀ T : Finset ℕ, (∀ p ∈ T, 1 ≤ (1 + p ^ n.factorization p).factorization 2) →
    T.card ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 := by
  intro T h
  calc T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 :=
      Finset.sum_le_sum h

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H3 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn
  dsimp only
  intro _hS4 _ha1 hsum_e _hR _hS _hcard _hge _hlt _hSprod
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hRdef
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hSdef
  have hdisj : Disjoint R S :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  have hunion : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [hRdef, hSdef, Finset.mem_erase, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp2, hpmem⟩
      by_cases h1 : n.factorization p = 1
      · exact Or.inr ⟨hpmem, hp2, h1⟩
      · exact Or.inl ⟨hpmem, hp2, h1⟩
    · rintro (⟨hpmem, hp2, _⟩ | ⟨hpmem, hp2, _⟩)
      · exact ⟨hp2, hpmem⟩
      · exact ⟨hp2, hpmem⟩
  have hsum_split : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) := by
    rw [hunion, Finset.sum_union hdisj]
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hR_ge : R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
    refine OMA.Helpers.card_le_sum_factorization_two n R ?_
    intro q hq
    obtain ⟨hqmem, hq2, _⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    obtain ⟨k, hk⟩ := (hqp.odd_of_ne_two hq2).pow (n := n.factorization q)
    have hdvd : 2 ∣ 1 + q ^ n.factorization q := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hS_split : ∑ p ∈ S, (1 + p).factorization 2 =
      (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2) +
      (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hS3 : 2 * (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 := by
    calc 2 * (S.filter (fun p => p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 :=
        Finset.sum_le_sum fun p hp => _hS p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hS1 : (S.filter (fun p => ¬ p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
    calc (S.filter (fun p => ¬ p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpmem, hp2, _⟩ := Finset.mem_filter.mp hpS
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
        obtain ⟨k, hk⟩ := (hpp.odd_of_ne_two hp2).pow (n := 1)
        have hdvd : 2 ∣ 1 + p := ⟨k + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hcard2 := _hcard
  -- Combine lower bound on sum with the card inequality to force R.card = 0.
  have hsum_lb : R.card + (S.filter (fun p => p % 4 = 3)).card + S.card ≤
      ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 +
      ((∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2) +
       (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2)) := by
    have hSfilter_sum : (S.filter (fun p => p % 4 = 3)).card + (S.filter (fun p => ¬ p % 4 = 3)).card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun p => p % 4 = 3)
    have hS3' := hS3
    have hS1' := hS1
    have hR_ge' := hR_ge
    linarith
  rw [← hS_split, ← hS_eq, ← hsum_split, hsum_e] at hsum_lb
  -- hsum_lb : R.card + filter + S.card ≤ n.factorization 2 + 1
  -- hcard2 : filter + S.card + R.card ≤ n.factorization 2 + 1 (same, reordered)
  -- These are the same. No contradiction.
  omega
