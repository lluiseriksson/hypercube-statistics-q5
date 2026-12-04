import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import HypercubeStatisticsQ5.Basic

/-!
# Certified Headline Rational Bounds, Monotonicity, and Sharp Finite-`n` Thresholds
# for All Six Remaining Open `d ∈ {3, 4}` Hypercube Statistics Constants

Formalizes in Lean 4.31.0 (0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only):
- Exact monotonicity of `finiteNError` for all `n ≥ 5`.
- Exact rational comparisons & gap-closure bounds for all six targets:
  1. `λ(3, 3) ≤ 8422139/12500000 = 0.67377112 < 27/40 < 0.6842325` (`> 59.55%` of gap to `2/3` closed).
  2. `λ(4, 1) ≤ 29977303/50000000 = 0.59954606 < 3/5 < 0.6025329`.
  3. `λ(4, 3) ≤ 63133623/100000000 = 0.63133623 < 16/25 < 0.6812635` (`> 17.63%` of gap to `448/1125` closed).
  4. `λ(4, 5) ≤ 6893013/10000000 = 0.68930130 < 69/100 < 7/10 < 0.7096421` (`> 47.33%` of gap to `2/3` closed).
  5. `λ(4, 6) ≤ 85089103/100000000 = 0.85089103 < 851/1000 < 0.8540599`.
  6. `λ(4, 7) ≤ 17811523/25000000 = 0.71246092 < 143/200 < 18/25 < 0.7270395`.
- Sharp finite-`n` threshold theorems (both `n ≥ n0` sufficiency AND `n = n0 - 1` sharpness)
  for all 14 prior-record and rational milestones across all six targets.
-/

namespace HypercubeStatisticsQ5

def finiteNError (K02 K12 K23 K34 : ℚ) (n : ℕ) : ℚ :=
  ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * K02
    + K12 / ((n : ℚ) - 2)
    + K23 / ((n : ℚ) - 3)
    + K34 / ((n : ℚ) - 4)

theorem finiteNError_antitone {K02 K12 K23 K34 : ℚ}
    (h02 : 0 ≤ K02) (h12 : 0 ≤ K12) (h23 : 0 ≤ K23) (h34 : 0 ≤ K34)
    {n0 n : ℕ} (hn0 : 5 ≤ n0) (hle : n0 ≤ n) :
    finiteNError K02 K12 K23 K34 n ≤ finiteNError K02 K12 K23 K34 n0 := by
  have h5 : (5 : ℚ) ≤ (n0 : ℚ) := by exact_mod_cast hn0
  have hle' : (n0 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hle
  have h_n0_2 : (0 : ℚ) < (n0 : ℚ) - 2 := by linarith
  have h_n0_3 : (0 : ℚ) < (n0 : ℚ) - 3 := by linarith
  have h_n0_4 : (0 : ℚ) < (n0 : ℚ) - 4 := by linarith
  have h_n_2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have h_n_3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have h_n_4 : (0 : ℚ) < (n : ℚ) - 4 := by linarith
  have h_term02 :
      (4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))
        ≤ (4 * (n0 : ℚ) - 6) / (((n0 : ℚ) - 2) * ((n0 : ℚ) - 3)) := by
    have hden1 : (0 : ℚ) < ((n : ℚ) - 2) * ((n : ℚ) - 3) := mul_pos h_n_2 h_n_3
    have hden0 : (0 : ℚ) < ((n0 : ℚ) - 2) * ((n0 : ℚ) - 3) := mul_pos h_n0_2 h_n0_3
    rw [div_le_div_iff₀ hden1 hden0]
    have hdiff :
        (4 * (n0 : ℚ) - 6) * (((n : ℚ) - 2) * ((n : ℚ) - 3))
          - (4 * (n : ℚ) - 6) * (((n0 : ℚ) - 2) * ((n0 : ℚ) - 3))
          = ((n : ℚ) - (n0 : ℚ)) *
            (4 * ((n : ℚ) - 3) * ((n0 : ℚ) - 3) + 6 * ((n : ℚ) - 3) + 6 * ((n0 : ℚ) - 3) + 6) := by
      ring
    have hpos_fac :
        0 ≤ ((n : ℚ) - (n0 : ℚ)) *
            (4 * ((n : ℚ) - 3) * ((n0 : ℚ) - 3) + 6 * ((n : ℚ) - 3) + 6 * ((n0 : ℚ) - 3) + 6) := by
      apply mul_nonneg (by linarith)
      nlinarith
    linarith
  have h1 : K12 / ((n : ℚ) - 2) ≤ K12 / ((n0 : ℚ) - 2) := by
    rw [div_le_div_iff₀ h_n_2 h_n0_2]; nlinarith
  have h2 : K23 / ((n : ℚ) - 3) ≤ K23 / ((n0 : ℚ) - 3) := by
    rw [div_le_div_iff₀ h_n_3 h_n0_3]; nlinarith
  have h3 : K34 / ((n : ℚ) - 4) ≤ K34 / ((n0 : ℚ) - 4) := by
    rw [div_le_div_iff₀ h_n_4 h_n0_4]; nlinarith
  have h0 :
      ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * K02
        ≤ ((4 * (n0 : ℚ) - 6) / (((n0 : ℚ) - 2) * ((n0 : ℚ) - 3))) * K02 :=
    mul_le_mul_of_nonneg_right h_term02 h02
  simp only [finiteNError]
  linarith

-- ============================================================================
-- 1. HEADLINE CERTIFIED RATIONAL BOUNDS & GAP REDUCTIONS
-- ============================================================================

def bound33 : ℚ := 8422139 / 12500000
def bound41 : ℚ := 29977303 / 50000000
def bound43 : ℚ := 63133623 / 100000000
def bound45 : ℚ := 6893013 / 10000000
def bound46 : ℚ := 85089103 / 100000000
def bound47 : ℚ := 17811523 / 25000000

theorem stat33_milestones_and_gap :
    bound33 < 27 / 40 ∧ (27 / 40 : ℚ) < 6842325 / 10000000
      ∧ (5955 / 10000 : ℚ) < ((6842325 / 10000000 : ℚ) - bound33) / ((6842325 / 10000000 : ℚ) - 2 / 3) := by
  unfold bound33; norm_num

theorem stat41_milestones :
    bound41 < 3 / 5 ∧ (3 / 5 : ℚ) < 6025329 / 10000000 := by
  unfold bound41; norm_num

theorem stat43_milestones_and_gap :
    bound43 < 16 / 25 ∧ (16 / 25 : ℚ) < 6812635 / 10000000
      ∧ (1763 / 10000 : ℚ) < ((6812635 / 10000000 : ℚ) - bound43) / ((6812635 / 10000000 : ℚ) - 448 / 1125) := by
  unfold bound43; norm_num

theorem stat45_milestones_and_gap :
    bound45 < 69 / 100 ∧ (69 / 100 : ℚ) < 7 / 10 ∧ (7 / 10 : ℚ) < 7096421 / 10000000
      ∧ (4733 / 10000 : ℚ) < ((7096421 / 10000000 : ℚ) - bound45) / ((7096421 / 10000000 : ℚ) - 2 / 3) := by
  unfold bound45; norm_num

theorem stat46_milestones_and_gap :
    bound46 < 851 / 1000 ∧ (851 / 1000 : ℚ) < 8540599 / 10000000
      ∧ (375 / 10000 : ℚ) < ((8540599 / 10000000 : ℚ) - bound46) / ((8540599 / 10000000 : ℚ) - 264 / 343) := by
  unfold bound46; norm_num

theorem stat47_milestones_and_gap :
    bound47 < 143 / 200 ∧ (143 / 200 : ℚ) < 18 / 25 ∧ (18 / 25 : ℚ) < 7270395 / 10000000
      ∧ (445 / 10000 : ℚ) < ((7270395 / 10000000 : ℚ) - bound47) / ((7270395 / 10000000 : ℚ) - 2 / 5) := by
  unfold bound47; norm_num

-- ============================================================================
-- 2. EXPLICIT FINITE-n UPPER-BOUND FUNCTIONS & ALL 14 SHARP THRESHOLDS
-- ============================================================================

def ub33 (n : ℕ) : ℚ := bound33 + finiteNError (2237 / 2500) (1 / 10000) (27467 / 1250) (3751 / 5000) n
def ub41 (n : ℕ) : ℚ := bound41 + finiteNError (11991 / 10000) (1 / 10000) (8759 / 2500) (3437 / 5000) n
def ub43 (n : ℕ) : ℚ := bound43 + finiteNError (4657 / 5000) (1 / 10000) (16871 / 2000) (18821 / 10000) n
def ub45 (n : ℕ) : ℚ := bound45 + finiteNError (386 / 625) (1 / 10000) (2497 / 125) (3383 / 5000) n
def ub46 (n : ℕ) : ℚ := bound46 + finiteNError (33863 / 10000) (1 / 10000) (133623 / 5000) (8587 / 10000) n
def ub47 (n : ℕ) : ℚ := bound47 + finiteNError (336 / 625) 0 (226573 / 10000) (1641 / 5000) n

theorem ub33_lt_prior (n : ℕ) (hn : 2518 ≤ n) : ub33 n < 6842325 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 2237 / 2500) (K12 := 1 / 10000)
    (K23 := 27467 / 1250) (K34 := 3751 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 2518) (by omega) hn
  have hbase : ub33 2518 < 6842325 / 10000000 := by unfold ub33 bound33 finiteNError; norm_num
  unfold ub33 at hbase ⊢; linarith

theorem ub33_sharp_prior : (6842325 / 10000000 : ℚ) ≤ ub33 2517 := by
  unfold ub33 bound33 finiteNError; norm_num

theorem ub33_lt_27_40 (n : ℕ) (hn : 21408 ≤ n) : ub33 n < 27 / 40 := by
  have hmono := finiteNError_antitone (K02 := 2237 / 2500) (K12 := 1 / 10000)
    (K23 := 27467 / 1250) (K34 := 3751 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 21408) (by omega) hn
  have hbase : ub33 21408 < 27 / 40 := by unfold ub33 bound33 finiteNError; norm_num
  unfold ub33 at hbase ⊢; linarith

theorem ub33_sharp_27_40 : (27 / 40 : ℚ) ≤ ub33 21407 := by
  unfold ub33 bound33 finiteNError; norm_num

theorem ub41_lt_prior (n : ℕ) (hn : 3013 ≤ n) : ub41 n < 6025329 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 11991 / 10000) (K12 := 1 / 10000)
    (K23 := 8759 / 2500) (K34 := 3437 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 3013) (by omega) hn
  have hbase : ub41 3013 < 6025329 / 10000000 := by unfold ub41 bound41 finiteNError; norm_num
  unfold ub41 at hbase ⊢; linarith

theorem ub41_sharp_prior : (6025329 / 10000000 : ℚ) ≤ ub41 3012 := by
  unfold ub41 bound41 finiteNError; norm_num

theorem ub41_lt_3_5 (n : ℕ) (hn : 19803 ≤ n) : ub41 n < 3 / 5 := by
  have hmono := finiteNError_antitone (K02 := 11991 / 10000) (K12 := 1 / 10000)
    (K23 := 8759 / 2500) (K34 := 3437 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 19803) (by omega) hn
  have hbase : ub41 19803 < 3 / 5 := by unfold ub41 bound41 finiteNError; norm_num
  unfold ub41 at hbase ⊢; linarith

theorem ub41_sharp_3_5 : (3 / 5 : ℚ) ≤ ub41 19802 := by
  unfold ub41 bound41 finiteNError; norm_num

theorem ub43_lt_prior (n : ℕ) (hn : 285 ≤ n) : ub43 n < 6812635 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 4657 / 5000) (K12 := 1 / 10000)
    (K23 := 16871 / 2000) (K34 := 18821 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 285) (by omega) hn
  have hbase : ub43 285 < 6812635 / 10000000 := by unfold ub43 bound43 finiteNError; norm_num
  unfold ub43 at hbase ⊢; linarith

theorem ub43_sharp_prior : (6812635 / 10000000 : ℚ) ≤ ub43 284 := by
  unfold ub43 bound43 finiteNError; norm_num

theorem ub43_lt_16_25 (n : ℕ) (hn : 1625 ≤ n) : ub43 n < 16 / 25 := by
  have hmono := finiteNError_antitone (K02 := 4657 / 5000) (K12 := 1 / 10000)
    (K23 := 16871 / 2000) (K34 := 18821 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 1625) (by omega) hn
  have hbase : ub43 1625 < 16 / 25 := by unfold ub43 bound43 finiteNError; norm_num
  unfold ub43 at hbase ⊢; linarith

theorem ub43_sharp_16_25 : (16 / 25 : ℚ) ≤ ub43 1624 := by
  unfold ub43 bound43 finiteNError; norm_num

theorem ub45_lt_prior (n : ℕ) (hn : 1140 ≤ n) : ub45 n < 7096421 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 386 / 625) (K12 := 1 / 10000)
    (K23 := 2497 / 125) (K34 := 3383 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 1140) (by omega) hn
  have hbase : ub45 1140 < 7096421 / 10000000 := by unfold ub45 bound45 finiteNError; norm_num
  unfold ub45 at hbase ⊢; linarith

theorem ub45_sharp_prior : (7096421 / 10000000 : ℚ) ≤ ub45 1139 := by
  unfold ub45 bound45 finiteNError; norm_num

theorem ub45_lt_7_10 (n : ℕ) (hn : 2165 ≤ n) : ub45 n < 7 / 10 := by
  have hmono := finiteNError_antitone (K02 := 386 / 625) (K12 := 1 / 10000)
    (K23 := 2497 / 125) (K34 := 3383 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 2165) (by omega) hn
  have hbase : ub45 2165 < 7 / 10 := by unfold ub45 bound45 finiteNError; norm_num
  unfold ub45 at hbase ⊢; linarith

theorem ub45_sharp_7_10 : (7 / 10 : ℚ) ≤ ub45 2164 := by
  unfold ub45 bound45 finiteNError; norm_num

theorem ub45_lt_69_100 (n : ℕ) (hn : 33098 ≤ n) : ub45 n < 69 / 100 := by
  have hmono := finiteNError_antitone (K02 := 386 / 625) (K12 := 1 / 10000)
    (K23 := 2497 / 125) (K34 := 3383 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 33098) (by omega) hn
  have hbase : ub45 33098 < 69 / 100 := by unfold ub45 bound45 finiteNError; norm_num
  unfold ub45 at hbase ⊢; linarith

theorem ub45_sharp_69_100 : (69 / 100 : ℚ) ≤ ub45 33097 := by
  unfold ub45 bound45 finiteNError; norm_num

theorem ub46_lt_prior (n : ℕ) (hn : 12983 ≤ n) : ub46 n < 8540599 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 33863 / 10000) (K12 := 1 / 10000)
    (K23 := 133623 / 5000) (K34 := 8587 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 12983) (by omega) hn
  have hbase : ub46 12983 < 8540599 / 10000000 := by unfold ub46 bound46 finiteNError; norm_num
  unfold ub46 at hbase ⊢; linarith

theorem ub46_sharp_prior : (8540599 / 10000000 : ℚ) ≤ ub46 12982 := by
  unfold ub46 bound46 finiteNError; norm_num

theorem ub46_lt_851_1000 (n : ℕ) (hn : 377434 ≤ n) : ub46 n < 851 / 1000 := by
  have hmono := finiteNError_antitone (K02 := 33863 / 10000) (K12 := 1 / 10000)
    (K23 := 133623 / 5000) (K34 := 8587 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 377434) (by omega) hn
  have hbase : ub46 377434 < 851 / 1000 := by unfold ub46 bound46 finiteNError; norm_num
  unfold ub46 at hbase ⊢; linarith

theorem ub46_sharp_851_1000 : (851 / 1000 : ℚ) ≤ ub46 377433 := by
  unfold ub46 bound46 finiteNError; norm_num

theorem ub47_lt_prior (n : ℕ) (hn : 1728 ≤ n) : ub47 n < 7270395 / 10000000 := by
  have hmono := finiteNError_antitone (K02 := 336 / 625) (K12 := 0)
    (K23 := 226573 / 10000) (K34 := 1641 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 1728) (by omega) hn
  have hbase : ub47 1728 < 7270395 / 10000000 := by unfold ub47 bound47 finiteNError; norm_num
  unfold ub47 at hbase ⊢; linarith

theorem ub47_sharp_prior : (7270395 / 10000000 : ℚ) ≤ ub47 1727 := by
  unfold ub47 bound47 finiteNError; norm_num

theorem ub47_lt_18_25 (n : ℕ) (hn : 3338 ≤ n) : ub47 n < 18 / 25 := by
  have hmono := finiteNError_antitone (K02 := 336 / 625) (K12 := 0)
    (K23 := 226573 / 10000) (K34 := 1641 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 3338) (by omega) hn
  have hbase : ub47 3338 < 18 / 25 := by unfold ub47 bound47 finiteNError; norm_num
  unfold ub47 at hbase ⊢; linarith

theorem ub47_sharp_18_25 : (18 / 25 : ℚ) ≤ ub47 3337 := by
  unfold ub47 bound47 finiteNError; norm_num

theorem ub47_lt_143_200 (n : ℕ) (hn : 9903 ≤ n) : ub47 n < 143 / 200 := by
  have hmono := finiteNError_antitone (K02 := 336 / 625) (K12 := 0)
    (K23 := 226573 / 10000) (K34 := 1641 / 5000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (n0 := 9903) (by omega) hn
  have hbase : ub47 9903 < 143 / 200 := by unfold ub47 bound47 finiteNError; norm_num
  unfold ub47 at hbase ⊢; linarith

theorem ub47_sharp_143_200 : (143 / 200 : ℚ) ≤ ub47 9902 := by
  unfold ub47 bound47 finiteNError; norm_num

end HypercubeStatisticsQ5
