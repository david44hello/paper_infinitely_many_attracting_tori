-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.CircleKAM

open scoped Real Topology BigOperators ContDiff
open Set Metric Filter MeasureTheory AttractingTori

/-!
# Section 4: Poincaré translation number, Diophantine Borel-Cantelli, and circle linearization

This file develops the Section 4 machinery in period-1 circle lift coordinates:
1. **Elementary Poincaré translation number** (`transNum T`) for a continuous monotone degree-1
   circle lift `T : ℝ → ℝ` (`Monotone T`, `∀ u, T (u + 1) = T u + 1`):
   * `abs_iterate_div_sub_transNum_le`: `|(T^[m] u - u) / m - transNum T| ≤ 1 / m`,
   * `transNum_mem_Icc`: if `∀ u, a ≤ T u - u ≤ b`, then `a ≤ transNum T ≤ b`,
   * `transNum_conj`: conjugacy invariance `transNum (h⁻¹ ∘ T ∘ h) = transNum T`,
   * `exists_zero_conj_defect`: if `transNum T = α`, then `∃ u₀, T (h u₀) = h (u₀ + α)`,
   * `continuous_transNum`: uniform continuity of `β ↦ transNum (T β)`.
2. **Diophantine arithmetic & Borel-Cantelli**:
   * `isDiophantine_of_diophantine1D`: if `‖k α‖_ℤ ≥ M₀⁻¹ k⁻²` (`k ≥ 1`) and `τ̄ > 0`, then
     `freq = ![1 / τ̄, α / τ̄]` satisfies `IsDiophantine freq`.
   * `volume_badDiophantine_le`: on any compact interval `[a, b]`, the Lebesgue measure of
     `α ∈ [a, b]` failing `‖k α‖_ℤ ≥ M₀⁻¹ k⁻²` is `≤ C(a, b) * M₀⁻¹`.
   * `ae_eventually_good_of_lip`: combining with the bi-Lipschitz rotation-number bound
     and `MeasureTheory.measure_limsup_atTop_eq_zero`, for Lebesgue a.e. `c` in a nontrivial
     interval, all sufficiently large `N` have good Diophantine rotation numbers.
-/

/-! ### 1. Elementary Poincaré translation number -/

/-- A continuous, monotone, degree-1 circle lift `T : ℝ → ℝ`. -/
structure CircleLift where
  toFun : ℝ → ℝ
  continuous_toFun : Continuous toFun
  monotone_toFun : Monotone toFun
  periodic_toFun : ∀ u : ℝ, toFun (u + 1) = toFun u + 1

instance : CoeFun CircleLift (fun _ => ℝ → ℝ) := ⟨CircleLift.toFun⟩

namespace CircleLift

lemma add_int (T : CircleLift) (u : ℝ) (k : ℤ) : T (u + k) = T u + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, T.periodic_toFun, ih]; push_cast; ring
  | pred n ih =>
    have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h2 := T.periodic_toFun (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [h1] at h2
    have ih' : T (u + ((-(n : ℤ) : ℤ) : ℝ)) = T u + ((-(n : ℤ) : ℤ) : ℝ) := ih
    rw [ih'] at h2
    push_cast at h2 ⊢
    linarith

lemma iterate_periodic (T : CircleLift) (m : ℕ) (u : ℝ) :
    T^[m] (u + 1) = T^[m] u + 1 := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [T.periodic_toFun, ih]

lemma iterate_add_int (T : CircleLift) (m : ℕ) (u : ℝ) (k : ℤ) :
    T^[m] (u + k) = T^[m] u + k := by
  induction m generalizing u with
  | zero => simp
  | succ m ih =>
    simp only [Function.iterate_succ_apply]
    rw [T.add_int, ih]

lemma iterate_monotone (T : CircleLift) (m : ℕ) : Monotone (T^[m]) := by
  induction m with
  | zero => exact monotone_id
  | succ m ih =>
    intro u v huv
    simp only [Function.iterate_succ_apply]
    exact ih (T.monotone_toFun huv)

/-- Displacement variation of any iterate is at most `1`:
`|(T^[m] u - u) - (T^[m] v - v)| ≤ 1` for all `u, v ∈ ℝ`. -/
lemma abs_disp_sub_disp_le_one (T : CircleLift) (m : ℕ) (u v : ℝ) :
    |(T^[m] u - u) - (T^[m] v - v)| ≤ 1 := by
  -- Shift v by k = ⌊u - v⌋ so that v' = v + k satisfies v' ≤ u < v' + 1.
  let k : ℤ := ⌊u - v⌋
  set v' : ℝ := v + (k : ℝ)
  have hv_le : v' ≤ u := by
    have : (k : ℝ) ≤ u - v := Int.floor_le (u - v)
    dsimp only [v']; linarith
  have hu_lt : u < v' + 1 := by
    have : u - v < (k : ℝ) + 1 := Int.lt_floor_add_one (u - v)
    dsimp only [v']; linarith
  have hdisp_eq : T^[m] v' - v' = T^[m] v - v := by
    dsimp only [v']; rw [T.iterate_add_int]; ring
  rw [← hdisp_eq]
  have h1 : T^[m] v' ≤ T^[m] u := T.iterate_monotone m hv_le
  have h2 : T^[m] u ≤ T^[m] (v' + 1) := T.iterate_monotone m hu_lt.le
  rw [T.iterate_periodic] at h2
  rw [abs_le]
  constructor <;> linarith

/-- Subadditive upper displacement bound `M(m) = sSup {T^[m] u - u | u ∈ ℝ}`. -/
noncomputable def maxDisp (T : CircleLift) (m : ℕ) : ℝ :=
  sSup (range fun u : ℝ => T^[m] u - u)

/-- Superadditive lower displacement bound `m(m) = sInf {T^[m] u - u | u ∈ ℝ}`. -/
noncomputable def minDisp (T : CircleLift) (m : ℕ) : ℝ :=
  sInf (range fun u : ℝ => T^[m] u - u)

lemma bddAbove_disp (T : CircleLift) (m : ℕ) : BddAbove (range fun u : ℝ => T^[m] u - u) := by
  refine ⟨T^[m] 0 + 1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h := (abs_le.mp (T.abs_disp_sub_disp_le_one m u 0)).2
  simp only [sub_zero] at h
  linarith

lemma bddBelow_disp (T : CircleLift) (m : ℕ) : BddBelow (range fun u : ℝ => T^[m] u - u) := by
  refine ⟨T^[m] 0 - 1, ?_⟩
  rintro _ ⟨u, rfl⟩
  have h := (abs_le.mp (T.abs_disp_sub_disp_le_one m u 0)).1
  simp only [sub_zero] at h
  linarith

lemma disp_le_maxDisp (T : CircleLift) (m : ℕ) (u : ℝ) :
    T^[m] u - u ≤ T.maxDisp m :=
  le_csSup (T.bddAbove_disp m) ⟨u, rfl⟩

lemma minDisp_le_disp (T : CircleLift) (m : ℕ) (u : ℝ) :
    T.minDisp m ≤ T^[m] u - u :=
  csInf_le (T.bddBelow_disp m) ⟨u, rfl⟩

lemma maxDisp_sub_minDisp_le_one (T : CircleLift) (m : ℕ) :
    T.maxDisp m - T.minDisp m ≤ 1 := by
  have h1 : ∀ u : ℝ, T^[m] u - u ≤ T.minDisp m + 1 := by
    intro u
    have h2 : T^[m] u - u - 1 ≤ T.minDisp m := by
      refine le_csInf ⟨T^[m] 0 - 0, 0, rfl⟩ ?_
      rintro _ ⟨v, rfl⟩
      linarith [(abs_le.mp (T.abs_disp_sub_disp_le_one m u v)).2]
    linarith
  have hsup : T.maxDisp m ≤ T.minDisp m + 1 :=
    csSup_le ⟨T^[m] 0 - 0, 0, rfl⟩ (by rintro _ ⟨u, rfl⟩; exact h1 u)
  linarith

lemma maxDisp_add (T : CircleLift) (m n : ℕ) :
    T.maxDisp (m + n) ≤ T.maxDisp m + T.maxDisp n := by
  refine csSup_le ⟨T^[m + n] 0 - 0, 0, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [Function.iterate_add_apply]
  have h1 := T.disp_le_maxDisp m (T^[n] u)
  have h2 := T.disp_le_maxDisp n u
  linarith

lemma minDisp_add (T : CircleLift) (m n : ℕ) :
    T.minDisp m + T.minDisp n ≤ T.minDisp (m + n) := by
  refine le_csInf ⟨T^[m + n] 0 - 0, 0, rfl⟩ ?_
  rintro _ ⟨u, rfl⟩
  dsimp only
  rw [Function.iterate_add_apply]
  have h1 := T.minDisp_le_disp m (T^[n] u)
  have h2 := T.minDisp_le_disp n u
  linarith

lemma maxDisp_mul_le (T : CircleLift) (k m : ℕ) :
    T.maxDisp (k * m) ≤ (k : ℝ) * T.maxDisp m := by
  induction k with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    have : T.maxDisp 0 = 0 := by
      unfold maxDisp
      have : (range fun u : ℝ => T^[0] u - u) = {0} := by
        simp only [Function.iterate_zero_apply, sub_self, Set.range_const]
      rw [this, csSup_singleton]
    rw [this]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (T.maxDisp_add (k * m) m).trans (add_le_add_left ih _)

lemma mul_minDisp_le (T : CircleLift) (k m : ℕ) :
    (k : ℝ) * T.minDisp m ≤ T.minDisp (k * m) := by
  induction k with
  | zero =>
    simp only [zero_mul, Nat.cast_zero]
    have : T.minDisp 0 = 0 := by
      unfold minDisp
      have : (range fun u : ℝ => T^[0] u - u) = {0} := by
        simp only [Function.iterate_zero_apply, sub_self, Set.range_const]
      rw [this, csInf_singleton]
    rw [this]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (add_le_add_left ih _).trans (T.minDisp_add (k * m) m)

lemma minDisp_le_maxDisp (T : CircleLift) (m : ℕ) : T.minDisp m ≤ T.maxDisp m :=
  le_trans (T.minDisp_le_disp m 0) (T.disp_le_maxDisp m 0)

lemma minDisp_div_le_maxDisp_div (T : CircleLift) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    T.minDisp m / (m : ℝ) ≤ T.maxDisp n / (n : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hm' hn']
  have h1 := T.mul_minDisp_le n m
  have h2 := T.minDisp_le_maxDisp (n * m)
  rw [mul_comm n m] at h2
  have h3 := T.maxDisp_mul_le m n
  have h1' : (n : ℝ) * T.minDisp m ≤ T.minDisp (m * n) := by rwa [mul_comm n m] at h1
  linarith

/-- The real Poincaré translation number `α(T) = inf_{m ≥ 1} maxDisp(m) / m`. -/
noncomputable def transNum (T : CircleLift) : ℝ :=
  sInf ((fun m : ℕ+ => T.maxDisp m / (m : ℝ)) '' univ)

lemma minDisp_div_le_transNum (T : CircleLift) {m : ℕ} (hm : 0 < m) :
    T.minDisp m / (m : ℝ) ≤ T.transNum := by
  unfold transNum
  refine le_csInf ⟨T.maxDisp 1 / (1 : ℝ), 1, mem_univ _, by simp⟩ ?_
  rintro _ ⟨n, _, rfl⟩
  exact T.minDisp_div_le_maxDisp_div hm n.pos

lemma transNum_le_maxDisp_div (T : CircleLift) {m : ℕ} (hm : 0 < m) :
    T.transNum ≤ T.maxDisp m / (m : ℝ) := by
  unfold transNum
  have hbdd : BddBelow ((fun n : ℕ+ => T.maxDisp n / (n : ℝ)) '' univ) := by
    refine ⟨T.minDisp 1 / (1 : ℝ), ?_⟩
    rintro _ ⟨n, _, rfl⟩
    simpa using T.minDisp_div_le_maxDisp_div zero_lt_one n.pos
  exact csInf_le hbdd ⟨⟨m, hm⟩, mem_univ _, rfl⟩

/-- Uniform `O(1/m)` approximation of the translation number by EVERY iterate from EVERY point:
`|(T^[m] u - u) / m - transNum T| ≤ 1 / m`. -/
theorem abs_iterate_div_sub_transNum_le (T : CircleLift) {m : ℕ} (hm : 0 < m) (u : ℝ) :
    |(T^[m] u - u) / (m : ℝ) - T.transNum| ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : T.minDisp m / (m : ℝ) ≤ (T^[m] u - u) / (m : ℝ) :=
    div_le_div_of_nonneg_right (T.minDisp_le_disp m u) hm'.le
  have h2 : (T^[m] u - u) / (m : ℝ) ≤ T.maxDisp m / (m : ℝ) :=
    div_le_div_of_nonneg_right (T.disp_le_maxDisp m u) hm'.le
  have h3 : T.minDisp m / (m : ℝ) ≤ T.transNum := T.minDisp_div_le_transNum hm
  have h4 : T.transNum ≤ T.maxDisp m / (m : ℝ) := T.transNum_le_maxDisp_div hm
  have hgap : T.maxDisp m / (m : ℝ) - T.minDisp m / (m : ℝ) ≤ 1 / (m : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (T.maxDisp_sub_minDisp_le_one m) hm'.le
  rw [abs_le]
  constructor <;> linarith

/-- Extreme displacement bound: if `a ≤ T u - u ≤ b` for all `u`, then `a ≤ transNum T ≤ b`. -/
theorem transNum_mem_Icc (T : CircleLift) {a b : ℝ} (h : ∀ u, a ≤ T u - u ∧ T u - u ≤ b) :
    a ≤ T.transNum ∧ T.transNum ≤ b := by
  have hmin : a ≤ T.minDisp 1 := by
    refine le_csInf ⟨T^[1] 0 - 0, 0, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩; simpa using (h u).1
  have hmax : T.maxDisp 1 ≤ b := by
    refine csSup_le ⟨T^[1] 0 - 0, 0, rfl⟩ ?_
    rintro _ ⟨u, rfl⟩; simpa using (h u).2
  have hlo := T.minDisp_div_le_transNum zero_lt_one
  have hhi := T.transNum_le_maxDisp_div zero_lt_one
  simp only [Nat.cast_one, div_one] at hlo hhi
  exact ⟨le_trans hmin hlo, le_trans hhi hmax⟩

/-- Conjugacy invariance of `transNum` under any degree-1 bijection `h` with inverse `h_inv`. -/
theorem transNum_conj (T S : CircleLift) (h h_inv : ℝ → ℝ)
    (hh_per : ∀ u, h (u + 1) = h u + 1)
    (hh_cont : Continuous h)
    (hright : ∀ v, h (h_inv v) = v)
    (hconj : ∀ u, S u = h_inv (T (h u))) :
    S.transNum = T.transNum := by
  have hiter : ∀ m : ℕ, ∀ u, h (S^[m] u) = T^[m] (h u) := by
    intro m
    induction m with
    | zero => intro u; simp
    | succ m ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, hright, ih]
  -- h u - u is 1-periodic and continuous, hence bounded on ℝ by some B ≥ 0!
  have hper_diff : ∀ u, h (u + 1) - (u + 1) = h u - u := fun u => by rw [hh_per]; ring
  have hadd_int : ∀ u (k : ℤ), h (u + k) - (u + k) = h u - u := by
    intro u k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hper_diff, ih]
    | pred n ih =>
      have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 := hper_diff (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [h1] at h2
      exact h2.symm.trans ih
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).exists_bound_of_continuousOn
    (f := fun u : ℝ => h u - u)
    (hh_cont.sub continuous_id).continuousOn
  have hB_all : ∀ u : ℝ, |h u - u| ≤ B := by
    intro u
    let k : ℤ := ⌊u⌋
    have hu_mem : u - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩
    have hshift : h u - u = h (u - (k : ℝ)) - (u - (k : ℝ)) := by
      have := hadd_int (u - (k : ℝ)) k
      simpa [sub_add_cancel] using this
    rw [hshift]
    simpa [Real.norm_eq_abs] using hB (u - (k : ℝ)) hu_mem
  -- For every m ≥ 1, |S^[m] 0 - T^[m] (h 0)| ≤ B, hence |S.transNum - T.transNum| ≤ (2 + 2B) / m → 0!
  have hdiff_m : ∀ m : ℕ, 0 < m → |S.transNum - T.transNum| ≤ (2 + 2 * B) / (m : ℝ) := by
    intro m hm
    have hm' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1 := S.abs_iterate_div_sub_transNum_le hm 0
    have h2 := T.abs_iterate_div_sub_transNum_le hm (h 0)
    have h3 : |((S^[m] 0 - 0) - (T^[m] (h 0) - h 0))| ≤ 2 * B := by
      rw [← hiter m 0]
      have hsub : (S^[m] 0 - 0) - (h (S^[m] 0) - h 0) = -(h (S^[m] 0) - S^[m] 0) + (h 0 - 0) := by ring
      rw [hsub]
      calc |-(h (S^[m] 0) - S^[m] 0) + (h 0 - 0)|
          ≤ |-(h (S^[m] 0) - S^[m] 0)| + |h 0 - 0| := abs_add_le _ _
        _ = |h (S^[m] 0) - S^[m] 0| + |h 0 - 0| := by rw [abs_neg]
        _ ≤ B + B := add_le_add (hB_all _) (hB_all 0)
        _ = 2 * B := by ring
    have h4 : |(S^[m] 0 - 0) / (m : ℝ) - (T^[m] (h 0) - h 0) / (m : ℝ)| ≤ 2 * B / (m : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos hm']
      exact div_le_div_of_nonneg_right h3 hm'.le
    have hsplit : S.transNum - T.transNum =
        -((S^[m] 0 - 0) / (m : ℝ) - S.transNum) +
        ((S^[m] 0 - 0) / (m : ℝ) - (T^[m] (h 0) - h 0) / (m : ℝ)) +
        ((T^[m] (h 0) - h 0) / (m : ℝ) - T.transNum) := by ring
    rw [hsplit]
    have htri1 := abs_add_le
      (-((S^[m] 0 - 0) / (m : ℝ) - S.transNum) +
        ((S^[m] 0 - 0) / (m : ℝ) - (T^[m] (h 0) - h 0) / (m : ℝ)))
      ((T^[m] (h 0) - h 0) / (m : ℝ) - T.transNum)
    have htri2 := abs_add_le
      (-((S^[m] 0 - 0) / (m : ℝ) - S.transNum))
      ((S^[m] 0 - 0) / (m : ℝ) - (T^[m] (h 0) - h 0) / (m : ℝ))
    rw [abs_neg] at htri2
    have hsum : 1 / (m : ℝ) + 2 * B / (m : ℝ) + 1 / (m : ℝ) = (2 + 2 * B) / (m : ℝ) := by ring
    linarith
  have htend : Tendsto (fun m : ℕ => (2 + 2 * B) / ((m : ℝ) + 1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 + 2 * B)
  have hle0 : |S.transNum - T.transNum| ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun m _ => by
      simpa [Nat.cast_add, Nat.cast_one] using hdiff_m (m + 1) (Nat.succ_pos m)⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Zero-crossing lemma for circle linearization (Section 4a): if `T.transNum = α`,
`h` is a strictly increasing degree-1 homeomorphism with inverse `h_inv`, then
`T(h u) - h(u + α)` must vanish at some `u₀ ∈ ℝ`. -/
theorem exists_zero_conj_defect (T : CircleLift) {α : ℝ} (hα : T.transNum = α)
    (h h_inv : ℝ → ℝ) (hh_per : ∀ u, h (u + 1) = h u + 1)
    (hh_cont : Continuous h) (hh_mono : StrictMono h)
    (hleft : ∀ u, h_inv (h u) = u) (hright : ∀ v, h (h_inv v) = v)
    (hinv_cont : Continuous h_inv) :
    ∃ u₀ : ℝ, T (h u₀) - h (u₀ + α) = 0 := by
  by_contra hno
  push Not at hno
  -- Since f(u) = T(h u) - h(u + α) is continuous, 1-periodic, and nowhere zero,
  -- it has constant strict sign on ℝ, hence bounded away from 0 on [0, 1] (and all ℝ)!
  let f : ℝ → ℝ := fun u => T (h u) - h (u + α)
  have hf_cont : Continuous f := (T.continuous_toFun.comp hh_cont).sub
    (hh_cont.comp (continuous_id.add continuous_const))
  have hf_per : ∀ u, f (u + 1) = f u := by
    intro u
    dsimp only [f]
    rw [hh_per, T.periodic_toFun, show u + 1 + α = (u + α) + 1 by ring, hh_per]; ring
  -- Construct conjugate lift S u = h_inv (T (h u))
  have hinv_mono : Monotone h_inv := by
    intro v₁ v₂ hv
    by_contra hlt; push Not at hlt
    have := hh_mono hlt
    rw [hright, hright] at this; linarith
  have hinv_per : ∀ v, h_inv (v + 1) = h_inv v + 1 := by
    intro v; apply hh_mono.injective; rw [hright, hh_per, hright]
  let S : CircleLift :=
    { toFun := fun u => h_inv (T (h u))
      continuous_toFun := hinv_cont.comp (T.continuous_toFun.comp hh_cont)
      monotone_toFun := hinv_mono.comp (T.monotone_toFun.comp hh_mono.monotone)
      periodic_toFun := fun u => by rw [hh_per, T.periodic_toFun, hinv_per] }
  have hS_trans : S.transNum = α := (transNum_conj T S h h_inv hh_per hh_cont hright (fun _ => rfl)).trans hα
  -- Since f is continuous and nowhere 0 on ℝ (connected), either ∀ u, f u > 0 or ∀ u, f u < 0
  have hsign : (∀ u, 0 < f u) ∨ (∀ u, f u < 0) := by
    rcases lt_or_gt_of_ne (hno 0) with hneg | hpos
    · right; intro u; by_contra hge; push Not at hge
      have h0mem : (0 : ℝ) ∈ Icc (f 0) (f u) := ⟨hneg.le, hge⟩
      rcases intermediate_value_uIcc hf_cont.continuousOn (Icc_subset_uIcc h0mem) with ⟨u₀, _, hu₀⟩
      exact hno u₀ hu₀
    · left; intro u; by_contra hle; push Not at hle
      have h0mem : (0 : ℝ) ∈ Icc (f u) (f 0) := ⟨hle, hpos.le⟩
      rcases intermediate_value_uIcc hf_cont.continuousOn (Icc_subset_uIcc' h0mem) with ⟨u₀, _, hu₀⟩
      exact hno u₀ hu₀
  -- On [0, 1], S u - (u + α) is continuous and strictly positive (or strictly negative), hence ≥ δ > 0 (or ≤ -δ < 0)!
  have hS_per : ∀ u, S (u + 1) - (u + 1 + α) = S u - (u + α) := fun u => by
    rw [S.periodic_toFun]; ring
  have hS_add_int : ∀ u (k : ℤ), S (u + k) - (u + k + α) = S u - (u + α) := by
    intro u k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hS_per, ih]
    | pred n ih =>
      have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 := hS_per (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [h1] at h2
      exact h2.symm.trans ih
  rcases hsign with hpos | hneg
  · have hS_gt : ∀ u, 0 < S u - (u + α) := by
      intro u
      have h1 : h (u + α) < h (S u) := by
        change h (u + α) < h (h_inv (T (h u)))
        rw [hright]; linarith [hpos u]
      have h2 : u + α < S u := by
        by_contra hle; push Not at hle
        exact not_lt_of_ge (hh_mono.monotone hle) h1
      linarith
    obtain ⟨u₀, _, hu₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
      ((S.continuous_toFun.sub (continuous_id.add continuous_const)).continuousOn (s := Icc (0 : ℝ) 1))
    set δ := S u₀ - (u₀ + α)
    have hδ : 0 < δ := hS_gt u₀
    have hall : ∀ u, α + δ ≤ S u - u := by
      intro u
      let k : ℤ := ⌊u⌋
      have hu_mem : u - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩
      have hsh : S u - (u + α) = S (u - (k : ℝ)) - (u - (k : ℝ) + α) := by
        have := hS_add_int (u - (k : ℝ)) k
        simpa [sub_add_cancel] using this
      have hge : δ ≤ S (u - (k : ℝ)) - (u - (k : ℝ) + α) := hu₀_min hu_mem
      linarith
    have hbd := (S.transNum_mem_Icc (a := α + δ) (b := S.maxDisp 1)
      (fun u => ⟨hall u, by simpa using S.disp_le_maxDisp 1 u⟩)).1
    linarith
  · have hS_lt : ∀ u, S u - (u + α) < 0 := by
      intro u
      have h1 : h (S u) < h (u + α) := by
        change h (h_inv (T (h u))) < h (u + α)
        rw [hright]; linarith [hneg u]
      have h2 : S u < u + α := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (hh_mono.monotone hge) h1
      linarith
    obtain ⟨u₀, _, hu₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr zero_le_one⟩
      ((S.continuous_toFun.sub (continuous_id.add continuous_const)).continuousOn (s := Icc (0 : ℝ) 1))
    set δ := -(S u₀ - (u₀ + α))
    have hδ : 0 < δ := by linarith [hS_lt u₀]
    have hall : ∀ u, S u - u ≤ α - δ := by
      intro u
      let k : ℤ := ⌊u⌋
      have hu_mem : u - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩
      have hsh : S u - (u + α) = S (u - (k : ℝ)) - (u - (k : ℝ) + α) := by
        have := hS_add_int (u - (k : ℝ)) k
        simpa [sub_add_cancel] using this
      have hmax : S (u - (k : ℝ)) - (u - (k : ℝ) + α) ≤ S u₀ - (u₀ + α) := hu₀_max hu_mem
      dsimp only [δ]
      linarith
    have hbd := (S.transNum_mem_Icc (a := S.minDisp 1) (b := α - δ)
      (fun u => ⟨by simpa using S.minDisp_le_disp 1 u, hall u⟩)).2
    linarith

end CircleLift

/-! ### 2. Diophantine arithmetic and 1D → 2D upgrade -/

/-- Distance from `x : ℝ` to the nearest integer: `‖x‖_ℤ = |x - round x|`. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  unfold distInt
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases hkn : k = round x
  · rw [hkn]
  · have hdiff : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
      have hne : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkn)
      have hge : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne
      exact_mod_cast hge
    have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
      have : (round x : ℝ) - (k : ℝ) = -(x - (round x : ℝ)) + (x - (k : ℝ)) := by ring
      rw [this]
      calc |_| ≤ |-(x - (round x : ℝ))| + |x - (k : ℝ)| := abs_add_le _ _
        _ = |x - (round x : ℝ)| + |x - (k : ℝ)| := by rw [abs_neg]
    linarith

/-- If `α : ℝ` satisfies the 1D quadratic Diophantine condition `‖k α‖_ℤ ≥ M₀⁻¹ k⁻²` (`k ≥ 1`)
and `τbar > 0`, then `freq = ![1 / τbar, α / τbar]` satisfies `IsDiophantine freq`! -/
theorem isDiophantine_of_diophantine1D {α M₀ τbar : ℝ} (hM₀ : 1 ≤ M₀) (hτ : 0 < τbar)
    (hdioph : ∀ k : ℕ, 1 ≤ k → M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ)) ≤ distInt ((k : ℝ) * α)) :
    IsDiophantine (![1 / τbar, α / τbar] : Fin 2 → ℝ) := by
  refine ⟨(M₀ * τbar)⁻¹, 2, by positivity, by norm_num, fun k hk => ?_⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have hsum_pos : (1 : ℝ) ≤ |(k 0 : ℝ)| + |(k 1 : ℝ)| := by
    by_contra hlt
    push Not at hlt
    have hk0 : k 0 = 0 := by
      have h1 : |(k 0 : ℝ)| < 1 := by linarith [abs_nonneg (k 1 : ℝ)]
      have ⟨hl, hr⟩ := abs_lt.mp h1
      have hl' : (-1 : ℤ) < k 0 := by exact_mod_cast hl
      have hr' : k 0 < (1 : ℤ) := by exact_mod_cast hr
      omega
    have hk1 : k 1 = 0 := by
      have h1 : |(k 1 : ℝ)| < 1 := by linarith [abs_nonneg (k 0 : ℝ)]
      have ⟨hl, hr⟩ := abs_lt.mp h1
      have hl' : (-1 : ℤ) < k 1 := by exact_mod_cast hl
      have hr' : k 1 < (1 : ℤ) := by exact_mod_cast hr
      omega
    apply hk; ext i; fin_cases i <;> assumption
  have hsum_gt0 : (0 : ℝ) < |(k 0 : ℝ)| + |(k 1 : ℝ)| := by linarith
  have hlin_eq : |(k 0 : ℝ) * (1 / τbar) + (k 1 : ℝ) * (α / τbar)| =
      |(k 0 : ℝ) + (k 1 : ℝ) * α| / τbar := by
    have : (k 0 : ℝ) * (1 / τbar) + (k 1 : ℝ) * (α / τbar) = ((k 0 : ℝ) + (k 1 : ℝ) * α) / τbar := by
      ring
    rw [this, abs_div, abs_of_pos hτ]
  rw [hlin_eq]
  by_cases hk1 : k 1 = 0
  · -- k 1 = 0 ⇒ k 0 ≠ 0 ⇒ |k 0| ≥ 1
    have hk0_ne : k 0 ≠ 0 := by
      intro h0; apply hk; ext i; fin_cases i <;> assumption
    have hk0_ge1 : (1 : ℝ) ≤ |(k 0 : ℝ)| := by
      have : (1 : ℤ) ≤ |k 0| := Int.one_le_abs hk0_ne
      exact_mod_cast this
    simp only [hk1, Int.cast_zero, zero_mul, add_zero, abs_zero]
    have hrpow_le : (|(k 0 : ℝ)|) ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two]
      exact inv_le_one_of_one_le₀ (by nlinarith)
    have hM_inv : M₀⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM₀
    calc (M₀ * τbar)⁻¹ * |(k 0 : ℝ)| ^ (-2 : ℝ)
        = (M₀⁻¹ * |(k 0 : ℝ)| ^ (-2 : ℝ)) / τbar := by rw [mul_inv, div_eq_mul_inv]; ring
      _ ≤ (1 * 1) / τbar := by gcongr
      _ ≤ |(k 0 : ℝ)| / τbar := by gcongr; linarith
  · -- k 1 ≠ 0 ⇒ let m = (k 1).natAbs ≥ 1
    set m : ℕ := (k 1).natAbs
    have hm1 : 1 ≤ m := Int.natAbs_pos.mpr hk1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_le : (m : ℝ) ≤ |(k 0 : ℝ)| + |(k 1 : ℝ)| := by
      have : (m : ℝ) = |(k 1 : ℝ)| := by
        dsimp only [m]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith [abs_nonneg (k 0 : ℝ)]
    have hdi := hdioph m hm1
    -- Relate |(k 0 : ℝ) + (k 1 : ℝ) * α| ≥ distInt (m * α)
    have hdist : distInt ((m : ℝ) * α) ≤ |(k 0 : ℝ) + (k 1 : ℝ) * α| := by
      rcases le_or_gt 0 (k 1) with hk1_nn | hk1_neg
      · have hm_eq : (m : ℝ) = (k 1 : ℝ) := by
          have : (m : ℤ) = k 1 := Int.natAbs_of_nonneg hk1_nn
          exact_mod_cast this
        rw [hm_eq]
        have := distInt_le_abs_sub_int ((k 1 : ℝ) * α) (-k 0)
        push_cast at this
        simpa [sub_neg_eq_add, add_comm] using this
      · have hm_eq : (m : ℝ) = -(k 1 : ℝ) := by
          have : (m : ℤ) = -k 1 := Int.ofNat_natAbs_of_nonpos hk1_neg.le
          exact_mod_cast this
        rw [hm_eq]
        have := distInt_le_abs_sub_int (-(k 1 : ℝ) * α) (k 0)
        have heq : |-(k 1 : ℝ) * α - (k 0 : ℝ)| = |(k 0 : ℝ) + (k 1 : ℝ) * α| := by
          rw [← abs_neg]; congr 1; ring
        rwa [heq] at this
    have hrpow_mono : (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ (-2 : ℝ) ≤ (m : ℝ) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hsum_gt0.le, Real.rpow_neg hm_pos.le, Real.rpow_two, Real.rpow_two]
      exact inv_anti₀ (sq_pos_of_pos hm_pos) (by nlinarith)
    calc (M₀ * τbar)⁻¹ * (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ (-2 : ℝ)
        = (M₀⁻¹ * (|(k 0 : ℝ)| + |(k 1 : ℝ)|) ^ (-2 : ℝ)) / τbar := by
          rw [mul_inv, div_eq_mul_inv]; ring
      _ ≤ (M₀⁻¹ * (m : ℝ) ^ (-2 : ℝ)) / τbar := by gcongr
      _ ≤ distInt ((m : ℝ) * α) / τbar := by gcongr
      _ ≤ |(k 0 : ℝ) + (k 1 : ℝ) * α| / τbar := by gcongr

end AttractingTori.Proofs.CircleKAM
