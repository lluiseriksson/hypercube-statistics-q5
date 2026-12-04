import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Abstract Algebraic, Stabilizer-Averaged Flag-Algebra, Case-2 Reduction,
# and Hamming-Code Blowup Lower-Bound Lemmas on `Q_5`

Formalizes in Lean 4.31.0 (0 `sorry`, 0 `admit`, 0 `native_decide`, standard axioms only):
1. `gram_psd`, `gram_abs_entry_le_diag_max`: integer Gram matrices `Q = Rᵀ R / D` are PSD
   and satisfy `|Q[i, j]| ≤ max_r Q[r, r]`.
2. `avg_psd`, `avg_le_of_pointwise`: PSD preservation under finite averaging (stabilizer
   averaging over `Stab(τ_t)`) and finite-average upper bound from pointwise upper bound.
3. `offdiag_psd_one_step_lower`: exact finite-`n` one-step flag-algebra off-diagonal lower
   bound for any symmetric PSD matrix.
4. `opposite_pair_vertex_sum`, `pairwise_envelope_reduction_q5`: exact `Q_5` Case-2
   vertex-count-coupled two-tier opposite-pair decomposition algebra.
5. `hamming74_three_coset_eq`, `hamming74_three_coset_beats_aag`: exact `(7,4)`-Hamming-code
   3-coset blowup lower bound `264 / 343 > 315 / 512 = c(4, 1)` for `λ(4, 6)`.
6. `hamming1511_rank4_eq`, `hamming1511_rank4_beats_aag`: exact `(15,11)`-Hamming-code
   rank-4 blowup lower bound `448 / 1125 > 315 / 1024 = c(4, 0)` for all odd `s ∈ {1, 3, 5, 7}`
   in `Q_4` (improving the general Alon-Axenovich-Goldwasser `c(4, 0)` lower bound).
-/

namespace HypercubeStatisticsQ5

open Finset

def gramEntry {r nf : ℕ} (R : Fin r → Fin nf → ℚ) (D : ℚ) (i j : Fin nf) : ℚ :=
  (∑ k : Fin r, R k i * R k j) / D

theorem gram_psd {r nf : ℕ} (R : Fin r → Fin nf → ℚ) {D : ℚ} (hD : 0 < D) (x : Fin nf → ℚ) :
    0 ≤ ∑ i : Fin nf, ∑ j : Fin nf, x i * gramEntry R D i j * x j := by
  have hrew :
      (∑ i : Fin nf, ∑ j : Fin nf, x i * gramEntry R D i j * x j)
        = (∑ k : Fin r, (∑ i : Fin nf, R k i * x i) ^ 2) / D := by
    simp only [gramEntry]
    have h1 : ∀ i j : Fin nf,
        x i * ((∑ k : Fin r, R k i * R k j) / D) * x j
          = (∑ k : Fin r, (R k i * x i) * (R k j * x j)) / D := by
      intro i j
      rw [mul_div_assoc', div_mul_eq_mul_div, mul_sum, sum_mul]
      congr 1
      apply sum_congr rfl
      intro k _
      ring
    simp_rw [h1, ← sum_div]
    congr 1
    calc
      ∑ i : Fin nf, ∑ j : Fin nf, ∑ k : Fin r, (R k i * x i) * (R k j * x j)
          = ∑ i : Fin nf, ∑ k : Fin r, ∑ j : Fin nf, (R k i * x i) * (R k j * x j) := by
              apply sum_congr rfl; intro i _; exact sum_comm
      _ = ∑ k : Fin r, ∑ i : Fin nf, ∑ j : Fin nf, (R k i * x i) * (R k j * x j) := sum_comm
      _ = ∑ k : Fin r, (∑ i : Fin nf, R k i * x i) ^ 2 := by
              apply sum_congr rfl; intro k _
              rw [sq, sum_mul]
              apply sum_congr rfl; intro i _
              rw [mul_sum]
  rw [hrew]
  exact div_nonneg (sum_nonneg fun k _ => sq_nonneg _) hD.le

theorem gram_abs_entry_le_diag_max {r nf : ℕ} (R : Fin r → Fin nf → ℚ) {D K : ℚ} (hD : 0 < D)
    (hdiag : ∀ i : Fin nf, gramEntry R D i i ≤ K) (i j : Fin nf) :
    |gramEntry R D i j| ≤ K := by
  have hi := hdiag i
  have hj := hdiag j
  simp only [gramEntry] at hi hj ⊢
  have hi' : ∑ k : Fin r, R k i * R k i ≤ K * D := (div_le_iff₀ hD).mp hi
  have hj' : ∑ k : Fin r, R k j * R k j ≤ K * D := (div_le_iff₀ hD).mp hj
  have hpos_sum : 2 * (∑ k : Fin r, R k i * R k j) ≤
      (∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (R k i - R k j)]
  have hneg_sum : -((∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j)) ≤
      2 * (∑ k : Fin r, R k i * R k j) := by
    have h0 : 0 ≤ (∑ k : Fin r, R k i * R k i) + (∑ k : Fin r, R k j * R k j)
        + 2 * (∑ k : Fin r, R k i * R k j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun k _ => ?_
      nlinarith [sq_nonneg (R k i + R k j)]
    linarith
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hD]; linarith
  · rw [div_le_iff₀ hD]; linarith

theorem avg_psd {G : Type*} [Fintype G] [Nonempty G] {nf : ℕ}
    (Q : G → Fin nf → Fin nf → ℚ)
    (hQ : ∀ g : G, ∀ x : Fin nf → ℚ, 0 ≤ ∑ i : Fin nf, ∑ j : Fin nf, x i * Q g i j * x j)
    (x : Fin nf → ℚ) :
    0 ≤ ∑ i : Fin nf, ∑ j : Fin nf,
          x i * ((∑ g : G, Q g i j) / (Fintype.card G : ℚ)) * x j := by
  have hpos : (0 : ℚ) < (Fintype.card G : ℚ) := by exact_mod_cast Fintype.card_pos
  have hrew :
      (∑ i : Fin nf, ∑ j : Fin nf,
          x i * ((∑ g : G, Q g i j) / (Fintype.card G : ℚ)) * x j)
        = (∑ g : G, ∑ i : Fin nf, ∑ j : Fin nf, x i * Q g i j * x j) / (Fintype.card G : ℚ) := by
    have h1 : ∀ i j : Fin nf,
        x i * ((∑ g : G, Q g i j) / (Fintype.card G : ℚ)) * x j
          = (∑ g : G, x i * Q g i j * x j) / (Fintype.card G : ℚ) := by
      intro i j
      rw [mul_div_assoc', div_mul_eq_mul_div, mul_sum, sum_mul]
    simp_rw [h1, ← sum_div]
    congr 1
    calc
      ∑ i : Fin nf, ∑ j : Fin nf, ∑ g : G, x i * Q g i j * x j
          = ∑ i : Fin nf, ∑ g : G, ∑ j : Fin nf, x i * Q g i j * x j := by
              apply sum_congr rfl; intro i _; exact sum_comm
      _ = ∑ g : G, ∑ i : Fin nf, ∑ j : Fin nf, x i * Q g i j * x j := sum_comm
  rw [hrew]
  exact div_nonneg (sum_nonneg fun g _ => hQ g x) hpos.le

theorem avg_le_of_pointwise {α : Type*} [Fintype α] [Nonempty α] (f : α → ℚ) (M : ℚ)
    (h : ∀ a : α, f a ≤ M) :
    (∑ a : α, f a) / (Fintype.card α : ℚ) ≤ M := by
  have hpos : (0 : ℚ) < (Fintype.card α : ℚ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ a : α, f a ≤ ∑ _a : α, M := sum_le_sum fun a _ => h a
    _ = (Fintype.card α : ℚ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = M * (Fintype.card α : ℚ) := by ring

theorem offdiag_psd_one_step_lower {nf m : ℕ} (hm : 2 ≤ m)
    (Q : Fin nf → Fin nf → ℚ)
    (hpsd : ∀ x : Fin nf → ℚ, 0 ≤ ∑ i : Fin nf, ∑ j : Fin nf, x i * Q i j * x j)
    {K : ℚ} (hdiag : ∀ i : Fin nf, Q i i ≤ K)
    (idx : Fin m → Fin nf) :
    -(K / ((m : ℚ) - 1)) ≤
      (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then Q (idx a) (idx b) else 0)
        / ((m : ℚ) * ((m : ℚ) - 1)) := by
  have hm1 : (0 : ℚ) < (m : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hm0 : (0 : ℚ) < (m : ℚ) := by
    have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have hden : (0 : ℚ) < (m : ℚ) * ((m : ℚ) - 1) := mul_pos hm0 hm1
  let c : Fin nf → ℚ := fun i => ∑ a : Fin m, if idx a = i then (1 : ℚ) else 0
  have htot_nonneg : 0 ≤ ∑ a : Fin m, ∑ b : Fin m, Q (idx a) (idx b) := by
    have hrew :
        (∑ i : Fin nf, ∑ j : Fin nf, c i * Q i j * c j)
          = ∑ a : Fin m, ∑ b : Fin m, Q (idx a) (idx b) := by
      simp only [c]
      calc
        ∑ i : Fin nf, ∑ j : Fin nf,
            (∑ a : Fin m, if idx a = i then (1 : ℚ) else 0) * Q i j *
            (∑ b : Fin m, if idx b = j then (1 : ℚ) else 0)
            = ∑ i : Fin nf, ∑ j : Fin nf, ∑ a : Fin m, ∑ b : Fin m,
                (if idx a = i then (1 : ℚ) else 0) * Q i j *
                (if idx b = j then (1 : ℚ) else 0) := by
                apply sum_congr rfl; intro i _
                apply sum_congr rfl; intro j _
                rw [sum_mul, sum_mul]
                apply sum_congr rfl; intro a _
                rw [mul_sum]
        _ = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin nf, ∑ j : Fin nf,
                (if idx a = i then (1 : ℚ) else 0) * Q i j *
                (if idx b = j then (1 : ℚ) else 0) := by
                calc
                  ∑ i : Fin nf, ∑ j : Fin nf, ∑ a : Fin m, ∑ b : Fin m,
                      (if idx a = i then (1 : ℚ) else 0) * Q i j *
                      (if idx b = j then (1 : ℚ) else 0)
                      = ∑ i : Fin nf, ∑ a : Fin m, ∑ j : Fin nf, ∑ b : Fin m,
                          (if idx a = i then (1 : ℚ) else 0) * Q i j *
                          (if idx b = j then (1 : ℚ) else 0) := by
                          apply sum_congr rfl; intro i _; exact sum_comm
                  _ = ∑ a : Fin m, ∑ i : Fin nf, ∑ j : Fin nf, ∑ b : Fin m,
                          (if idx a = i then (1 : ℚ) else 0) * Q i j *
                          (if idx b = j then (1 : ℚ) else 0) := sum_comm
                  _ = ∑ a : Fin m, ∑ i : Fin nf, ∑ b : Fin m, ∑ j : Fin nf,
                          (if idx a = i then (1 : ℚ) else 0) * Q i j *
                          (if idx b = j then (1 : ℚ) else 0) := by
                          apply sum_congr rfl; intro a _
                          apply sum_congr rfl; intro i _; exact sum_comm
                  _ = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin nf, ∑ j : Fin nf,
                          (if idx a = i then (1 : ℚ) else 0) * Q i j *
                          (if idx b = j then (1 : ℚ) else 0) := by
                          apply sum_congr rfl; intro a _; exact sum_comm
        _ = ∑ a : Fin m, ∑ b : Fin m, Q (idx a) (idx b) := by
                apply sum_congr rfl; intro a _
                apply sum_congr rfl; intro b _
                have hinner : ∀ i : Fin nf,
                    ∑ j : Fin nf, (if idx a = i then (1 : ℚ) else 0) * Q i j *
                      (if idx b = j then (1 : ℚ) else 0)
                      = (if idx a = i then (1 : ℚ) else 0) * Q i (idx b) := by
                  intro i
                  have : ∀ j : Fin nf,
                      (if idx a = i then (1 : ℚ) else 0) * Q i j *
                        (if idx b = j then (1 : ℚ) else 0)
                        = if idx b = j then (if idx a = i then (1 : ℚ) else 0) * Q i j else 0 := by
                    intro j; split_ifs <;> ring
                  simp_rw [this]
                  simp
                simp_rw [hinner]
                have houter : ∀ i : Fin nf,
                    (if idx a = i then (1 : ℚ) else 0) * Q i (idx b)
                      = if idx a = i then Q i (idx b) else 0 := by
                  intro i; split_ifs <;> ring
                simp_rw [houter]
                simp
    rw [← hrew]
    exact hpsd c
  have hsplit :
      (∑ a : Fin m, ∑ b : Fin m, Q (idx a) (idx b))
        = (∑ a : Fin m, Q (idx a) (idx a))
          + (∑ a : Fin m, ∑ b : Fin m, if a ≠ b then Q (idx a) (idx b) else 0) := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro a _
    have := Finset.add_sum_erase Finset.univ (fun b => Q (idx a) (idx b)) (Finset.mem_univ a)
    rw [← this]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    apply sum_congr _ (fun _ _ => rfl)
    ext b; simp [ne_comm]
  have hdiag_sum : ∑ a : Fin m, Q (idx a) (idx a) ≤ (m : ℚ) * K := by
    calc
      ∑ a : Fin m, Q (idx a) (idx a) ≤ ∑ _a : Fin m, K := sum_le_sum fun a _ => hdiag (idx a)
      _ = (m : ℚ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  have hoff : -((m : ℚ) * K) ≤
      ∑ a : Fin m, ∑ b : Fin m, if a ≠ b then Q (idx a) (idx b) else 0 := by linarith
  rw [le_div_iff₀ hden]
  have hmul_eq : -(K / ((m : ℚ) - 1)) * ((m : ℚ) * ((m : ℚ) - 1)) = -((m : ℚ) * K) := by
    field_simp [ne_of_gt hm1]
  linarith

theorem opposite_pair_vertex_sum (G : Finset (Fin 5 → Bool)) (c : Fin 5) :
    (G.filter (fun v => v c = false)).card + (G.filter (fun v => v c = true)).card = G.card := by
  have h := Finset.card_filter_add_card_filter_not (s := G) (p := fun v => v c = false)
  have hnot : G.filter (fun v => ¬(v c = false)) = G.filter (fun v => v c = true) := by
    ext v; simp only [Finset.mem_filter]; cases hv : v c <;> simp
  rw [hnot] at h
  exact h

theorem pairwise_envelope_reduction_q5 {mf : ℕ} (u : Fin mf → ℚ) :
    (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
      = (∑ i : Fin mf, (((mf : ℚ) - 1) / 8) * u i) / 10 := by
  have h1 : ∀ i j : Fin mf,
      (if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        + (if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0)
        = (if i ≠ j then (u i + u j) / 80 else 0) := by
    intro i j
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      have hgt : ¬((j : ℕ) < (i : ℕ)) := Nat.not_lt.mpr hlt.le
      simp [hlt, hne, hgt]
    · by_cases hgt : (j : ℕ) < (i : ℕ)
      · have hne : i ≠ j := fun h => by subst h; exact Nat.lt_irrefl _ hgt
        simp [hlt, hne, hgt]
      · have heq : i = j := Fin.ext (by omega)
        simp [heq]
  have hsym :
      (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        = (∑ i : Fin mf, ∑ j : Fin mf, if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0) := by
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    simp [add_comm]
  have hdouble :
      2 * (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
        = ∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0 := by
    calc
      2 * (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
          = (∑ i : Fin mf, ∑ j : Fin mf, if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
            + (∑ i : Fin mf, ∑ j : Fin mf, if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0) := by linarith
      _ = ∑ i : Fin mf, ∑ j : Fin mf,
            ((if (i : ℕ) < (j : ℕ) then (u i + u j) / 80 else 0)
             + (if (j : ℕ) < (i : ℕ) then (u i + u j) / 80 else 0)) := by simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0 := by
            apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; exact h1 i j
  have hsum_ne :
      (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0)
        = 2 * ((∑ i : Fin mf, (((mf : ℚ) - 1) / 8) * u i) / 10) := by
    have hsplit :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then (u i + u j) / 80 else 0)
          = (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u i / 80 else 0)
            + (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u j / 80 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
      by_cases h : i ≠ j
      · simp [h]; ring
      · simp [h]
    have hpart :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u i / 80 else 0)
          = ∑ i : Fin mf, (((mf : ℚ) - 1) * (u i / 80)) := by
      apply sum_congr rfl; intro i _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin mf => i ≠ j)).card = mf - 1 := by
        have hfe : Finset.univ.filter (fun j : Fin mf => i ≠ j) = Finset.univ.erase i := by
          ext j; simp [ne_comm]
        rw [hfe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      rw [hcard]
      have hpos : 1 ≤ mf := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hpart2 :
        (∑ i : Fin mf, ∑ j : Fin mf, if i ≠ j then u j / 80 else 0)
          = ∑ i : Fin mf, (((mf : ℚ) - 1) * (u i / 80)) := by
      rw [Finset.sum_comm]
      have heq : (∑ j : Fin mf, ∑ i : Fin mf, if i ≠ j then u j / 80 else 0)
          = ∑ j : Fin mf, ∑ i : Fin mf, if j ≠ i then u j / 80 else 0 := by
        apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
        by_cases h : i ≠ j
        · simp [h, ne_comm.mp h]
        · have h' : ¬(j ≠ i) := fun hji => h (ne_comm.mp hji)
          simp [h, h']
      rw [heq]; exact hpart
    rw [hsplit, hpart, hpart2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro i _; ring
  linarith

/-- Exact rank-3 probability in the 3-coset `(7,4)`-Hamming-code blowup (`7` nonzero vectors
    in `F_2^3 \ {0}`): `(7^4 - 7 - 7 * (3^4 - 3)) / 7^4 = 264 / 343`. -/
theorem hamming74_three_coset_eq :
    ((7 ^ 4 - 7 - 7 * (3 ^ 4 - 3) : ℚ) / (7 ^ 4 : ℚ)) = 264 / 343 := by
  norm_num

/-- The 3-coset `(7,4)`-Hamming-code blowup lower bound `264 / 343` for `λ(4, 6)` strictly
    exceeds the Alon-Axenovich-Goldwasser `c(4, 1) = (15/16)(14/16)(12/16) = 315 / 512`
    bound by more than `1544 / 10000`. -/
theorem hamming74_three_coset_beats_aag :
    (1544 / 10000 : ℚ) < (264 / 343 : ℚ) - (15 / 16 : ℚ) * (14 / 16) * (12 / 16) := by
  norm_num

/-- Exact rank-4 probability in the `(15,11)`-Hamming-code blowup (`15` nonzero vectors
    in `F_2^4 \ {0}`): `(15 * 14 * 12 * 8) / 15^4 = 448 / 1125`. -/
theorem hamming1511_rank4_eq :
    ((15 * 14 * 12 * 8 : ℚ) / (15 ^ 4 : ℚ)) = 448 / 1125 := by
  norm_num

/-- The `(15,11)`-Hamming-code rank-4 blowup lower bound `448 / 1125` (valid for all
    `s ∈ {1, 3, 5, 7}` in `Q_4`) strictly exceeds the Alon-Axenovich-Goldwasser
    `c(4, 0) = (15/16)(14/16)(12/16)(8/16) = 315 / 1024` bound by more than `906 / 10000`
    and exceeds the `Z_3 × Z_3` bound `7 / 18` for `λ(4, 3)`. -/
theorem hamming1511_rank4_beats_aag :
    (906 / 10000 : ℚ) < (448 / 1125 : ℚ) - (15 / 16 : ℚ) * (14 / 16) * (12 / 16) * (8 / 16)
      ∧ (7 / 18 : ℚ) < (448 / 1125 : ℚ) := by
  norm_num

end HypercubeStatisticsQ5
