import OMAStatements.S_oeis_a103677
import Mathlib

-- Problem: A103677: Numbers m such that in binary representation m! doesn't contain 5!.
-- The statement is a finite decidable equality of sets of naturals. We prove it by
-- extensionality, splitting on each listed value, and kernel computation of factorials.

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a103677.main := by
  ext m
  constructor
  · intro hm
    simp only [Set.mem_setOf_eq] at hm
    by_contra hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    revert hm
    by_cases h0 : m = 0 <;> by_cases h1 : m = 1 <;> by_cases h2 : m = 2 <;>
      by_cases h3 : m = 3 <;> by_cases h4 : m = 4 <;> by_cases h6 : m = 6 <;>
      by_cases h7 : m = 7 <;> by_cases h8 : m = 8 <;> by_cases h9 : m = 9 <;>
      by_cases h11 : m = 11 <;> by_cases h13 : m = 13 <;> by_cases h14 : m = 14 <;>
      by_cases h15 : m = 15 <;> by_cases h16 : m = 16 <;> by_cases h17 : m = 17 <;>
      by_cases h18 : m = 18 <;> by_cases h19 : m = 19 <;> by_cases h20 : m = 20 <;>
      by_cases h21 : m = 21 <;> by_cases h24 : m = 24 <;> by_cases h26 : m = 26 <;>
      by_cases h28 : m = 28 <;> by_cases h30 : m = 30 <;> by_cases h31 : m = 31 <;>
      by_cases h32 : m = 32 <;> by_cases h36 : m = 36 <;> by_cases h46 : m = 46 <;>
      by_cases h53 : m = 53 <;> by_cases h58 : m = 58 <;> by_cases h65 : m = 65 <;>
      simp_all only [not_false_eq_true, not_true_eq_false, IsEmpty.forall_iff,
        Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  · intro hm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    simp only [Set.mem_setOf_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    all_goals decide +kernel
