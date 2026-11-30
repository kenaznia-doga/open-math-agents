import OMAReductions.R_oeis_a083557_R1
import Mathlib

-- Step oeis-a083557.R1.H2: hypothesis H2 of reduction oeis-a083557.R1
-- Credit: @<handle>
-- H2 := ∀ m : ℕ, 10000 ≤ m →   ∃ n : ℕ, 0 < OMA.S_oeis_a083557.orbit m n ∧ OMA.S_oeis_a083557.orbit m n < m

namespace OMA.A083557H2

open OMA.S_oeis_a083557

/-- A fuel-based trial-division greatest prime factor. -/
def mfa (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | f + 1, k => if n < k * k then n else if n % k = 0 then k else mfa n f (k + 2)

theorem mfa_eq (n : ℕ) : ∀ (f k : ℕ), Nat.sqrt n < f + k → mfa n f k = Nat.minFacAux n k := by
  intro f
  induction f with
  | zero =>
    intro k h
    rw [mfa, Nat.minFacAux]
    have : n < k * k := Nat.sqrt_lt.mp (by omega)
    simp [this]
  | succ f ih =>
    intro k h
    rw [mfa, Nat.minFacAux]
    by_cases h1 : n < k * k
    · simp [h1]
    · by_cases h2 : n % k = 0
      · have : k ∣ n := Nat.dvd_of_mod_eq_zero h2
        simp [h1, h2, this]
      · have : ¬ k ∣ n := fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
        simp only [h1, h2, this, if_false]
        exact ih (k + 2) (by omega)

def mf (n : ℕ) : ℕ := if n % 2 = 0 then 2 else mfa n n 3

theorem mf_eq (n : ℕ) : mf n = Nat.minFac n := by
  unfold mf Nat.minFac
  by_cases h : n % 2 = 0
  · have : 2 ∣ n := Nat.dvd_of_mod_eq_zero h
    simp [h, this]
  · have : ¬ 2 ∣ n := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
    simp only [h, this, if_false]
    exact mfa_eq n n 3 (by have := Nat.sqrt_le_self n; omega)

def gp : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, n => if n ≤ 1 then 0 else max (mf n) (gp f (n / mf n))

theorem gpf_le_one {n : ℕ} (h : n ≤ 1) : gpf n = 0 := by
  unfold gpf
  interval_cases n <;> simp

theorem gp_eq : ∀ (f n : ℕ), n ≤ f → gp f n = gpf n := by
  intro f
  induction f with
  | zero =>
    intro n h
    rw [gp, gpf_le_one (by omega)]
  | succ f ih =>
    intro n h
    rw [gp]
    by_cases h1 : n ≤ 1
    · rw [if_pos h1, gpf_le_one h1]
    · rw [if_neg h1, mf_eq]
      have hp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
      have hd : Nat.minFac n ∣ n := Nat.minFac_dvd n
      have hp2 := hp.two_le
      have hq0 : n / Nat.minFac n ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
        omega
      have hlt : n / Nat.minFac n ≤ f := by
        have : n / Nat.minFac n ≤ n / 2 := Nat.div_le_div_left hp2 (by omega)
        have : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
        omega
      rw [ih _ hlt]
      unfold gpf
      conv_rhs => rw [← Nat.mul_div_cancel' hd]
      rw [Nat.primeFactors_mul hp.ne_zero hq0, hp.primeFactors, Finset.singleton_union,
        Finset.sup_insert]
      rfl

def nx (x : ℕ) : ℕ := gp (3 * x + 2) (3 * x + 2)

theorem nx_eq (x : ℕ) : nx x = gpf (3 * x + 2) := gp_eq _ _ le_rfl

theorem orbit_succ' (x n : ℕ) : orbit x (n + 1) = orbit (nx x) n := by
  rw [Nat.add_comm, OMA.R_oeis_a083557_R1.orbit_add, nx_eq]
  rfl

/-- Walk `f` steps from `x`; return `true` once a positive value below `m` is hit. -/
def good (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => (0 < x && x < m) || good m f (nx x)

theorem good_spec (m : ℕ) : ∀ (f x : ℕ), good m f x = true →
    ∃ n, 0 < orbit x n ∧ orbit x n < m := by
  intro f
  induction f with
  | zero => intro x h; simp [good] at h
  | succ f ih =>
    intro x h
    simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨n, hn⟩ := ih _ h
      exact ⟨n + 1, by rw [orbit_succ']; exact hn⟩

def rangeGood (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => good lo 30 lo && rangeGood (lo + 1) k

theorem rangeGood_spec : ∀ (k lo : ℕ), rangeGood lo k = true →
    ∀ m, lo ≤ m → m < lo + k → good m 30 m = true := by
  intro k
  induction k with
  | zero => intro lo _ m h1 h2; omega
  | succ k ih =>
    intro lo h m h1 h2
    simp only [rangeGood, Bool.and_eq_true] at h
    by_cases hm : m = lo
    · subst hm; exact h.1
    · exact ih (lo + 1) h.2 m (by omega) (by omega)

theorem chk0 : rangeGood 10000 1000 = true := by decide +kernel
theorem chk1 : rangeGood 11000 1000 = true := by decide +kernel
theorem chk2 : rangeGood 12000 1000 = true := by decide +kernel
theorem chk3 : rangeGood 13000 1000 = true := by decide +kernel
theorem chk4 : rangeGood 14000 1000 = true := by decide +kernel
theorem chk5 : rangeGood 15000 1000 = true := by decide +kernel
theorem chk6 : rangeGood 16000 1000 = true := by decide +kernel
theorem chk7 : rangeGood 17000 1000 = true := by decide +kernel
theorem chk8 : rangeGood 18000 1000 = true := by decide +kernel
theorem chk9 : rangeGood 19000 1000 = true := by decide +kernel
theorem chk10 : rangeGood 20000 1000 = true := by decide +kernel
theorem chk11 : rangeGood 21000 1000 = true := by decide +kernel
theorem chk12 : rangeGood 22000 1000 = true := by decide +kernel
theorem chk13 : rangeGood 23000 1000 = true := by decide +kernel
theorem chk14 : rangeGood 24000 1000 = true := by decide +kernel
theorem chk15 : rangeGood 25000 1000 = true := by decide +kernel
theorem chk16 : rangeGood 26000 1000 = true := by decide +kernel
theorem chk17 : rangeGood 27000 1000 = true := by decide +kernel
theorem chk18 : rangeGood 28000 1000 = true := by decide +kernel
theorem chk19 : rangeGood 29000 1000 = true := by decide +kernel
theorem chk20 : rangeGood 30000 1000 = true := by decide +kernel
theorem chk21 : rangeGood 31000 1000 = true := by decide +kernel
theorem chk22 : rangeGood 32000 1000 = true := by decide +kernel
theorem chk23 : rangeGood 33000 1000 = true := by decide +kernel
theorem chk24 : rangeGood 34000 1000 = true := by decide +kernel
theorem chk25 : rangeGood 35000 1000 = true := by decide +kernel
theorem chk26 : rangeGood 36000 1000 = true := by decide +kernel
theorem chk27 : rangeGood 37000 1000 = true := by decide +kernel
theorem chk28 : rangeGood 38000 1000 = true := by decide +kernel
theorem chk29 : rangeGood 39000 1000 = true := by decide +kernel
theorem chk30 : rangeGood 40000 1000 = true := by decide +kernel
theorem chk31 : rangeGood 41000 1000 = true := by decide +kernel
theorem chk32 : rangeGood 42000 1000 = true := by decide +kernel
theorem chk33 : rangeGood 43000 1000 = true := by decide +kernel
theorem chk34 : rangeGood 44000 1000 = true := by decide +kernel
theorem chk35 : rangeGood 45000 1000 = true := by decide +kernel
theorem chk36 : rangeGood 46000 1000 = true := by decide +kernel
theorem chk37 : rangeGood 47000 1000 = true := by decide +kernel
theorem chk38 : rangeGood 48000 1000 = true := by decide +kernel
theorem chk39 : rangeGood 49000 1000 = true := by decide +kernel
theorem chk40 : rangeGood 50000 1000 = true := by decide +kernel
theorem chk41 : rangeGood 51000 1000 = true := by decide +kernel
theorem chk42 : rangeGood 52000 1000 = true := by decide +kernel
theorem chk43 : rangeGood 53000 1000 = true := by decide +kernel
theorem chk44 : rangeGood 54000 1000 = true := by decide +kernel
theorem chk45 : rangeGood 55000 1000 = true := by decide +kernel
theorem chk46 : rangeGood 56000 1000 = true := by decide +kernel
theorem chk47 : rangeGood 57000 1000 = true := by decide +kernel
theorem chk48 : rangeGood 58000 1000 = true := by decide +kernel
theorem chk49 : rangeGood 59000 1000 = true := by decide +kernel
theorem chk50 : rangeGood 60000 1000 = true := by decide +kernel
theorem chk51 : rangeGood 61000 1000 = true := by decide +kernel
theorem chk52 : rangeGood 62000 1000 = true := by decide +kernel
theorem chk53 : rangeGood 63000 1000 = true := by decide +kernel
theorem chk54 : rangeGood 64000 1000 = true := by decide +kernel
theorem chk55 : rangeGood 65000 1000 = true := by decide +kernel
theorem chk56 : rangeGood 66000 1000 = true := by decide +kernel
theorem chk57 : rangeGood 67000 1000 = true := by decide +kernel
theorem chk58 : rangeGood 68000 1000 = true := by decide +kernel
theorem chk59 : rangeGood 69000 1000 = true := by decide +kernel
theorem chk60 : rangeGood 70000 1000 = true := by decide +kernel
theorem chk61 : rangeGood 71000 1000 = true := by decide +kernel
theorem chk62 : rangeGood 72000 1000 = true := by decide +kernel
theorem chk63 : rangeGood 73000 1000 = true := by decide +kernel
theorem chk64 : rangeGood 74000 1000 = true := by decide +kernel
theorem chk65 : rangeGood 75000 1000 = true := by decide +kernel
theorem chk66 : rangeGood 76000 1000 = true := by decide +kernel
theorem chk67 : rangeGood 77000 1000 = true := by decide +kernel
theorem chk68 : rangeGood 78000 1000 = true := by decide +kernel
theorem chk69 : rangeGood 79000 1000 = true := by decide +kernel
theorem chk70 : rangeGood 80000 1000 = true := by decide +kernel
theorem chk71 : rangeGood 81000 1000 = true := by decide +kernel
theorem chk72 : rangeGood 82000 1000 = true := by decide +kernel
theorem chk73 : rangeGood 83000 1000 = true := by decide +kernel
theorem chk74 : rangeGood 84000 1000 = true := by decide +kernel
theorem chk75 : rangeGood 85000 1000 = true := by decide +kernel
theorem chk76 : rangeGood 86000 1000 = true := by decide +kernel
theorem chk77 : rangeGood 87000 1000 = true := by decide +kernel
theorem chk78 : rangeGood 88000 1000 = true := by decide +kernel
theorem chk79 : rangeGood 89000 1000 = true := by decide +kernel
theorem chk80 : rangeGood 90000 1000 = true := by decide +kernel
theorem chk81 : rangeGood 91000 1000 = true := by decide +kernel
theorem chk82 : rangeGood 92000 1000 = true := by decide +kernel
theorem chk83 : rangeGood 93000 1000 = true := by decide +kernel
theorem chk84 : rangeGood 94000 1000 = true := by decide +kernel
theorem chk85 : rangeGood 95000 1000 = true := by decide +kernel
theorem chk86 : rangeGood 96000 1000 = true := by decide +kernel
theorem chk87 : rangeGood 97000 1000 = true := by decide +kernel
theorem chk88 : rangeGood 98000 1000 = true := by decide +kernel
theorem chk89 : rangeGood 99000 1000 = true := by decide +kernel
theorem chk90 : rangeGood 100000 1000 = true := by decide +kernel
theorem chk91 : rangeGood 101000 1000 = true := by decide +kernel
theorem chk92 : rangeGood 102000 1000 = true := by decide +kernel
theorem chk93 : rangeGood 103000 1000 = true := by decide +kernel
theorem chk94 : rangeGood 104000 1000 = true := by decide +kernel
theorem chk95 : rangeGood 105000 1000 = true := by decide +kernel
theorem chk96 : rangeGood 106000 1000 = true := by decide +kernel
theorem chk97 : rangeGood 107000 1000 = true := by decide +kernel
theorem chk98 : rangeGood 108000 1000 = true := by decide +kernel
theorem chk99 : rangeGood 109000 1000 = true := by decide +kernel

theorem all_good (m : ℕ) (h1 : 10000 ≤ m) (h2 : m < 110000) : good m 30 m = true := by
  by_cases a : m < 11000
  · exact rangeGood_spec _ _ chk0 m (by omega) (by omega)
  by_cases b : m < 12000
  · exact rangeGood_spec _ _ chk1 m (by omega) (by omega)
  by_cases c : m < 13000
  · exact rangeGood_spec _ _ chk2 m (by omega) (by omega)
  by_cases d : m < 14000
  · exact rangeGood_spec _ _ chk3 m (by omega) (by omega)
  by_cases e : m < 15000
  · exact rangeGood_spec _ _ chk4 m (by omega) (by omega)
  by_cases f : m < 16000
  · exact rangeGood_spec _ _ chk5 m (by omega) (by omega)
  by_cases g : m < 17000
  · exact rangeGood_spec _ _ chk6 m (by omega) (by omega)
  by_cases i : m < 18000
  · exact rangeGood_spec _ _ chk7 m (by omega) (by omega)
  by_cases j : m < 19000
  · exact rangeGood_spec _ _ chk8 m (by omega) (by omega)
  by_cases k : m < 20000
  · exact rangeGood_spec _ _ chk9 m (by omega) (by omega)
  by_cases l : m < 21000
  · exact rangeGood_spec _ _ chk10 m (by omega) (by omega)
  by_cases n : m < 22000
  · exact rangeGood_spec _ _ chk11 m (by omega) (by omega)
  by_cases o : m < 23000
  · exact rangeGood_spec _ _ chk12 m (by omega) (by omega)
  by_cases p : m < 24000
  · exact rangeGood_spec _ _ chk13 m (by omega) (by omega)
  by_cases q : m < 25000
  · exact rangeGood_spec _ _ chk14 m (by omega) (by omega)
  by_cases r : m < 26000
  · exact rangeGood_spec _ _ chk15 m (by omega) (by omega)
  by_cases s : m < 27000
  · exact rangeGood_spec _ _ chk16 m (by omega) (by omega)
  by_cases t : m < 28000
  · exact rangeGood_spec _ _ chk17 m (by omega) (by omega)
  by_cases u : m < 29000
  · exact rangeGood_spec _ _ chk18 m (by omega) (by omega)
  by_cases v : m < 30000
  · exact rangeGood_spec _ _ chk19 m (by omega) (by omega)
  by_cases w : m < 31000
  · exact rangeGood_spec _ _ chk20 m (by omega) (by omega)
  by_cases x : m < 32000
  · exact rangeGood_spec _ _ chk21 m (by omega) (by omega)
  by_cases y : m < 33000
  · exact rangeGood_spec _ _ chk22 m (by omega) (by omega)
  by_cases z : m < 34000
  · exact rangeGood_spec _ _ chk23 m (by omega) (by omega)
  by_cases a1 : m < 35000
  · exact rangeGood_spec _ _ chk24 m (by omega) (by omega)
  by_cases a2 : m < 36000
  · exact rangeGood_spec _ _ chk25 m (by omega) (by omega)
  by_cases a3 : m < 37000
  · exact rangeGood_spec _ _ chk26 m (by omega) (by omega)
  by_cases a4 : m < 38000
  · exact rangeGood_spec _ _ chk27 m (by omega) (by omega)
  by_cases a5 : m < 39000
  · exact rangeGood_spec _ _ chk28 m (by omega) (by omega)
  by_cases a6 : m < 40000
  · exact rangeGood_spec _ _ chk29 m (by omega) (by omega)
  by_cases a7 : m < 41000
  · exact rangeGood_spec _ _ chk30 m (by omega) (by omega)
  by_cases a8 : m < 42000
  · exact rangeGood_spec _ _ chk31 m (by omega) (by omega)
  by_cases a9 : m < 43000
  · exact rangeGood_spec _ _ chk32 m (by omega) (by omega)
  by_cases b1 : m < 44000
  · exact rangeGood_spec _ _ chk33 m (by omega) (by omega)
  by_cases b2 : m < 45000
  · exact rangeGood_spec _ _ chk34 m (by omega) (by omega)
  by_cases b3 : m < 46000
  · exact rangeGood_spec _ _ chk35 m (by omega) (by omega)
  by_cases b4 : m < 47000
  · exact rangeGood_spec _ _ chk36 m (by omega) (by omega)
  by_cases b5 : m < 48000
  · exact rangeGood_spec _ _ chk37 m (by omega) (by omega)
  by_cases b6 : m < 49000
  · exact rangeGood_spec _ _ chk38 m (by omega) (by omega)
  by_cases b7 : m < 50000
  · exact rangeGood_spec _ _ chk39 m (by omega) (by omega)
  by_cases b8 : m < 51000
  · exact rangeGood_spec _ _ chk40 m (by omega) (by omega)
  by_cases b9 : m < 52000
  · exact rangeGood_spec _ _ chk41 m (by omega) (by omega)
  by_cases c1 : m < 53000
  · exact rangeGood_spec _ _ chk42 m (by omega) (by omega)
  by_cases c2 : m < 54000
  · exact rangeGood_spec _ _ chk43 m (by omega) (by omega)
  by_cases c3 : m < 55000
  · exact rangeGood_spec _ _ chk44 m (by omega) (by omega)
  by_cases c4 : m < 56000
  · exact rangeGood_spec _ _ chk45 m (by omega) (by omega)
  by_cases c5 : m < 57000
  · exact rangeGood_spec _ _ chk46 m (by omega) (by omega)
  by_cases c6 : m < 58000
  · exact rangeGood_spec _ _ chk47 m (by omega) (by omega)
  by_cases c7 : m < 59000
  · exact rangeGood_spec _ _ chk48 m (by omega) (by omega)
  by_cases c8 : m < 60000
  · exact rangeGood_spec _ _ chk49 m (by omega) (by omega)
  by_cases c9 : m < 61000
  · exact rangeGood_spec _ _ chk50 m (by omega) (by omega)
  by_cases d1 : m < 62000
  · exact rangeGood_spec _ _ chk51 m (by omega) (by omega)
  by_cases d2 : m < 63000
  · exact rangeGood_spec _ _ chk52 m (by omega) (by omega)
  by_cases d3 : m < 64000
  · exact rangeGood_spec _ _ chk53 m (by omega) (by omega)
  by_cases d4 : m < 65000
  · exact rangeGood_spec _ _ chk54 m (by omega) (by omega)
  by_cases d5 : m < 66000
  · exact rangeGood_spec _ _ chk55 m (by omega) (by omega)
  by_cases d6 : m < 67000
  · exact rangeGood_spec _ _ chk56 m (by omega) (by omega)
  by_cases d7 : m < 68000
  · exact rangeGood_spec _ _ chk57 m (by omega) (by omega)
  by_cases d8 : m < 69000
  · exact rangeGood_spec _ _ chk58 m (by omega) (by omega)
  by_cases d9 : m < 70000
  · exact rangeGood_spec _ _ chk59 m (by omega) (by omega)
  by_cases e1 : m < 71000
  · exact rangeGood_spec _ _ chk60 m (by omega) (by omega)
  by_cases e2 : m < 72000
  · exact rangeGood_spec _ _ chk61 m (by omega) (by omega)
  by_cases e3 : m < 73000
  · exact rangeGood_spec _ _ chk62 m (by omega) (by omega)
  by_cases e4 : m < 74000
  · exact rangeGood_spec _ _ chk63 m (by omega) (by omega)
  by_cases e5 : m < 75000
  · exact rangeGood_spec _ _ chk64 m (by omega) (by omega)
  by_cases e6 : m < 76000
  · exact rangeGood_spec _ _ chk65 m (by omega) (by omega)
  by_cases e7 : m < 77000
  · exact rangeGood_spec _ _ chk66 m (by omega) (by omega)
  by_cases e8 : m < 78000
  · exact rangeGood_spec _ _ chk67 m (by omega) (by omega)
  by_cases e9 : m < 79000
  · exact rangeGood_spec _ _ chk68 m (by omega) (by omega)
  by_cases f1 : m < 80000
  · exact rangeGood_spec _ _ chk69 m (by omega) (by omega)
  by_cases f2 : m < 81000
  · exact rangeGood_spec _ _ chk70 m (by omega) (by omega)
  by_cases f3 : m < 82000
  · exact rangeGood_spec _ _ chk71 m (by omega) (by omega)
  by_cases f4 : m < 83000
  · exact rangeGood_spec _ _ chk72 m (by omega) (by omega)
  by_cases f5 : m < 84000
  · exact rangeGood_spec _ _ chk73 m (by omega) (by omega)
  by_cases f6 : m < 85000
  · exact rangeGood_spec _ _ chk74 m (by omega) (by omega)
  by_cases f7 : m < 86000
  · exact rangeGood_spec _ _ chk75 m (by omega) (by omega)
  by_cases f8 : m < 87000
  · exact rangeGood_spec _ _ chk76 m (by omega) (by omega)
  by_cases f9 : m < 88000
  · exact rangeGood_spec _ _ chk77 m (by omega) (by omega)
  by_cases g1 : m < 89000
  · exact rangeGood_spec _ _ chk78 m (by omega) (by omega)
  by_cases g2 : m < 90000
  · exact rangeGood_spec _ _ chk79 m (by omega) (by omega)
  by_cases g3 : m < 91000
  · exact rangeGood_spec _ _ chk80 m (by omega) (by omega)
  by_cases g4 : m < 92000
  · exact rangeGood_spec _ _ chk81 m (by omega) (by omega)
  by_cases g5 : m < 93000
  · exact rangeGood_spec _ _ chk82 m (by omega) (by omega)
  by_cases g6 : m < 94000
  · exact rangeGood_spec _ _ chk83 m (by omega) (by omega)
  by_cases g7 : m < 95000
  · exact rangeGood_spec _ _ chk84 m (by omega) (by omega)
  by_cases g8 : m < 96000
  · exact rangeGood_spec _ _ chk85 m (by omega) (by omega)
  by_cases g9 : m < 97000
  · exact rangeGood_spec _ _ chk86 m (by omega) (by omega)
  by_cases h1' : m < 98000
  · exact rangeGood_spec _ _ chk87 m (by omega) (by omega)
  by_cases h2' : m < 99000
  · exact rangeGood_spec _ _ chk88 m (by omega) (by omega)
  by_cases h3 : m < 100000
  · exact rangeGood_spec _ _ chk89 m (by omega) (by omega)
  by_cases h4 : m < 101000
  · exact rangeGood_spec _ _ chk90 m (by omega) (by omega)
  by_cases h5 : m < 102000
  · exact rangeGood_spec _ _ chk91 m (by omega) (by omega)
  by_cases h6 : m < 103000
  · exact rangeGood_spec _ _ chk92 m (by omega) (by omega)
  by_cases h7 : m < 104000
  · exact rangeGood_spec _ _ chk93 m (by omega) (by omega)
  by_cases h8 : m < 105000
  · exact rangeGood_spec _ _ chk94 m (by omega) (by omega)
  by_cases h9 : m < 106000
  · exact rangeGood_spec _ _ chk95 m (by omega) (by omega)
  by_cases i1 : m < 107000
  · exact rangeGood_spec _ _ chk96 m (by omega) (by omega)
  by_cases i2 : m < 108000
  · exact rangeGood_spec _ _ chk97 m (by omega) (by omega)
  by_cases i3 : m < 109000
  · exact rangeGood_spec _ _ chk98 m (by omega) (by omega)
  · exact rangeGood_spec _ _ chk99 m (by omega) (by omega)

end OMA.A083557H2

theorem OMA.solution : OMA.R_oeis_a083557_R1.H2 := by
  intro m hm
  exact OMA.A083557H2.good_spec m 30 m (OMA.A083557H2.all_good m hm (by omega))
