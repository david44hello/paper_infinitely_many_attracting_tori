-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.Order6Averaging
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.AveragingMain

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex
open AttractingTori.Proofs.AveragingCore AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.Order6Averaging

/-!
# Order-6 Holomorphic Averaging Engine (Section 2a & 6a)

Constructs the explicit order-6 averaging transformation
`W(θ, φ, s) = (φ, s) + ∑_{q=1}^6 (U_q^φ, U_q^s)(θ, φ, s, c)`
and averaged autonomous vector field
`A(s, c) = (2N + s, 0) + ∑_{q=2}^6 (A_q^φ, A_q^s)(s, c)`
for ANY `(h : WPoly s₀ c₀ R₀ 1, v₂ : WPoly s₀ c₀ R₀ 0)` with `h.coeff 0 0 = 0`,
`h.wnorm ≤ C_h * η`, `v₂.wnorm ≤ C_v * η^2`.

Proves:
1. Uniform-in-`N` Wiener norm bounds `‖U_q‖_W, ‖A_q‖_W ≤ C_avg * η^q` (`q = 1..6`).
2. Exact second-order radial drift `A_2^s = v₂ + ⟨h_s * u⟩` (with `⟨h_φ * v⟩ = 0` whenever
   `∀ n, h.coeff n 0 = 0`).
3. Exact `O(η^7)` holomorphic defect bound at `z = 1` on `|Im φ| ≤ δ_φ`,
   `s ∈ ball s₀ (R₀ / 3)`, `c ∈ ball c₀ (R₀ / 3)`, uniformly for all `θ ∈ ℝ`.
4. Invertibility of `D_y W = I + O(η)` and `O(η^7)` holomorphic pulled-back remainder `(Rφ, Rs)`.
-/

section Helpers

variable {s₀ c₀ rad : ℝ}

/-- `radQ R₀ m = R₀ - m * (R₀ / 12)`: linear disc shrinkage schedule for `0 ≤ m ≤ 11`. -/
noncomputable def radQ (R₀ : ℝ) (m : ℕ) : ℝ := R₀ - (m : ℝ) * (R₀ / 12)

lemma radQ_pos {R₀ : ℝ} (hR₀ : 0 < R₀) {m : ℕ} (hm : m ≤ 11) : 0 < radQ R₀ m := by
  unfold radQ
  have hm' : (m : ℝ) ≤ 11 := by exact_mod_cast hm
  nlinarith

lemma radQ_le_R₀ {R₀ : ℝ} (hR₀ : 0 < R₀) (m : ℕ) : radQ R₀ m ≤ R₀ := by
  unfold radQ
  have : 0 ≤ (m : ℝ) * (R₀ / 12) := by positivity
  linarith

lemma radQ_anti {R₀ : ℝ} (hR₀ : 0 < R₀) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    radQ R₀ m₂ ≤ radQ R₀ m₁ := by
  unfold radQ
  have : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hle
  nlinarith

lemma radQ_strictAnti {R₀ : ℝ} (hR₀ : 0 < R₀) {m₁ m₂ : ℕ} (hlt : m₁ < m₂) :
    radQ R₀ m₂ < radQ R₀ m₁ := by
  unfold radQ
  have : (m₁ : ℝ) < (m₂ : ℝ) := by exact_mod_cast hlt
  nlinarith

lemma radQ_sub_succ (R₀ : ℝ) (m : ℕ) : radQ R₀ m - radQ R₀ (m + 1) = R₀ / 12 := by
  unfold radQ; push_cast; ring

/-- Shrink a `ZSeries` to a smaller disc. -/
noncomputable def zShrink {rad₁ rad₂ : ℝ} (hle : rad₂ ≤ rad₁) (P : ZSeries s₀ c₀ rad₁) :
    ZSeries s₀ c₀ rad₂ :=
  fun k => (P k).shrink hle

lemma eval_zShrink {rad₁ rad₂ : ℝ} (hle : rad₂ ≤ rad₁) (P : ZSeries s₀ c₀ rad₁)
    (k : ℕ) (θ φ s c : ℂ) :
    (zShrink hle P k).eval θ φ s c = (P k).eval θ φ s c := rfl

lemma wnorm_zShrink {rad₁ rad₂ : ℝ} (hle : rad₂ ≤ rad₁) (P : ZSeries s₀ c₀ rad₁) (k : ℕ) :
    (zShrink hle P k).wnorm = (P k).wnorm := rfl

/-- `wnorm` of `WPoly.zero` is `0`. -/
lemma wnorm_wpolyZero {J : ℕ} : (WPoly.zero s₀ c₀ rad J).wnorm = 0 := by
  simp [WPoly.wnorm, WPoly.zero]

/-- `wnorm` of `WPoly.mean` is at most `F.wnorm`. -/
lemma wnorm_mean_le {J : ℕ} (F : WPoly s₀ c₀ rad J) : F.mean.wnorm ≤ F.wnorm := by
  unfold WPoly.wnorm WPoly.mean
  dsimp only
  rw [tsum_eq_single (0 : ℤ)]
  · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, and_self]
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by rw [Finset.mem_Icc]; omega
    exact (Finset.single_le_sum (f := fun j => F.maj 0 j) (fun j _ => F.maj_nonneg 0 j) h0).trans
      (F.summable_maj_sum.le_tsum (0 : ℤ) (fun n _ => Finset.sum_nonneg fun j _ => F.maj_nonneg n j))
  · intro n hn; simp [hn]

/-- `wnorm` of `WPoly.neg` equals `F.wnorm`. -/
lemma wnorm_neg_eq {J : ℕ} (F : WPoly s₀ c₀ rad J) : F.neg.wnorm = F.wnorm := rfl

/-- `wnorm` of `WPoly.widenJ` equals `F.wnorm`. -/
lemma wnorm_widenJ_le {J J' : ℕ} (hle : J ≤ J') (F : WPoly s₀ c₀ rad J) :
    (F.widenJ hle).wnorm ≤ F.wnorm := by
  unfold WPoly.wnorm WPoly.widenJ
  dsimp only
  refine le_of_eq ?_
  congr 1; ext n
  have hsub : Finset.Icc (-(J : ℤ)) (J : ℤ) ⊆ Finset.Icc (-(J' : ℤ)) (J' : ℤ) := fun j hj => by
    rw [Finset.mem_Icc] at hj ⊢; omega
  exact (Finset.sum_subset hsub fun j _ hj_not => by
    have hj_big : J < j.natAbs := by rw [Finset.mem_Icc] at hj_not; omega
    exact F.maj_supp n j hj_big).symm

/-- `wnorm` of `WPoly.smul a F` is at most `|a| * F.wnorm`. -/
lemma wnorm_smul_le' (a : ℝ) {J : ℕ} (F : WPoly s₀ c₀ rad J) :
    (F.smul a).wnorm ≤ |a| * F.wnorm := by
  unfold WPoly.wnorm WPoly.smul
  dsimp only
  simp_rw [← Finset.mul_sum, tsum_mul_left]
  exact le_refl _

/-- If `P` vanishes at `k = 0`, then `zPow P a k` vanishes for all `k < a`! -/
lemma zPow_eval_eq_zero_of_lt (P : ZSeries s₀ c₀ rad)
    (h0 : ∀ θ φ s c, (P 0).eval θ φ s c = 0) (a : ℕ) :
    ∀ k < a, ∀ (θ : ℝ) {φ s c : ℂ}, s ∈ ball (s₀ : ℂ) rad → c ∈ ball (c₀ : ℂ) rad →
      (zPow P a k).eval (θ : ℂ) φ s c = 0 := by
  induction a with
  | zero => intro k hk; omega
  | succ a ih =>
    intro k hk θ φ s c hs hc
    rw [zPow]; unfold zMul
    rw [eval_wpolySumRange (k + 1) _ θ hs hc]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [hm', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs hc]
    by_cases hlt : m < a
    · rw [ih m hlt θ hs hc, zero_mul]
    · have hkm : k - m = 0 := by omega
      rw [hkm, h0, mul_zero]

/-- If `P.wnorm 0 = 0`, then `(zPow P a k).wnorm = 0` for all `k < a`! -/
lemma zPow_wnorm_eq_zero_of_lt (P : ZSeries s₀ c₀ rad) (h0 : (P 0).wnorm = 0) (a : ℕ) :
    ∀ k < a, (zPow P a k).wnorm = 0 := by
  induction a with
  | zero => intro k hk; omega
  | succ a ih =>
    intro k hk
    refine le_antisymm ?_ (zPow P (a + 1) k).wnorm_nonneg
    rw [zPow]; unfold zMul
    refine (wnorm_wpolySumRange_le (k + 1) _).trans ?_
    have hsum0 : ∑ m ∈ Finset.range (k + 1),
        (if hm : m ≤ k then wpolyCast (by omega : m + (k - m) = k) ((zPow P a m).mul (P (k - m)))
          else WPoly.zero s₀ c₀ rad k).wnorm ≤ 0 := by
      calc ∑ m ∈ Finset.range (k + 1), _
          ≤ ∑ _m ∈ Finset.range (k + 1), (0 : ℝ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            simp only [hm', ↓reduceDIte, wnorm_wpolyCast]
            refine (WPoly.wnorm_mul_le _ _).trans ?_
            by_cases hlt : m < a
            · rw [ih m hlt, zero_mul]
            · have hkm : k - m = 0 := by omega
              rw [hkm, h0, mul_zero]
        _ = 0 := Finset.sum_const_zero
    exact hsum0

/-- Exact `zMul` evaluation agreement when two `ZSeries` agree up to `M`. -/
lemma zMul_congr_upto (P₁ P₂ Q₁ Q₂ : ZSeries s₀ c₀ rad) {M : ℕ}
    (hP : ∀ k ≤ M, P₁ k = P₂ k) (hQ : ∀ k ≤ M, Q₁ k = Q₂ k) :
    ∀ q ≤ M, zMul P₁ Q₁ q = zMul P₂ Q₂ q := by
  intro q hq
  unfold zMul
  congr 1; ext k
  split_ifs with hk
  · congr 1
    rw [hP k (hk.trans hq), hQ (q - k) (by omega)]
  · rfl

/-- `zPow` commutes with `zShrink` on `eval`! -/
lemma eval_zPow_zShrink {rad₁ rad₂ : ℝ} (hle : rad₂ ≤ rad₁) (P : ZSeries s₀ c₀ rad₁)
    (a q : ℕ) (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad₂) (hc : c ∈ ball (c₀ : ℂ) rad₂) :
    (zPow (zShrink hle P) a q).eval (θ : ℂ) φ s c = (zPow P a q).eval (θ : ℂ) φ s c := by
  induction a generalizing q with
  | zero =>
    cases q with
    | zero => simp [zPow, zOne, eval_wpolyOne]
    | succ q => simp [zPow, zOne, WPoly.eval_zero]
  | succ a ih =>
    rw [zPow, zPow]; unfold zMul
    rw [eval_wpolySumRange (q + 1) _ θ hs hc,
        eval_wpolySumRange (q + 1) _ θ (ball_subset_ball hle hs) (ball_subset_ball hle hc)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte, eval_wpolyCast,
      WPoly.eval_mul _ _ θ hs hc,
      WPoly.eval_mul _ _ θ (ball_subset_ball hle hs) (ball_subset_ball hle hc),
      ih k, eval_zShrink]

/-- `zMul` commutes with `zShrink` on `eval`! -/
lemma eval_zMul_zShrink {rad₁ rad₂ : ℝ} (hle : rad₂ ≤ rad₁) (P Q : ZSeries s₀ c₀ rad₁)
    (q : ℕ) (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad₂) (hc : c ∈ ball (c₀ : ℂ) rad₂) :
    (zMul (zShrink hle P) (zShrink hle Q) q).eval (θ : ℂ) φ s c =
      (zMul P Q q).eval (θ : ℂ) φ s c := by
  unfold zMul
  rw [eval_wpolySumRange (q + 1) _ θ hs hc,
      eval_wpolySumRange (q + 1) _ θ (ball_subset_ball hle hs) (ball_subset_ball hle hc)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [hk', ↓reduceDIte, eval_wpolyCast,
    WPoly.eval_mul _ _ θ hs hc,
    WPoly.eval_mul _ _ θ (ball_subset_ball hle hs) (ball_subset_ball hle hc),
    eval_zShrink]

end Helpers

/-! ### 1. Exact Shear-Term Cancellation `⟨h_φ * v⟩ = 0` -/

/-- If `h : WPoly s₀ c₀ rad 1` has `h.coeff n 0 = 0` for all `n` (pure `j = ±1` modes),
then `⟨(∂_φ h) * v⟩ = 0` where `u = L⁻¹ h`, `v = L⁻¹ u`!
Algebraic proof: on mode `(0, 0)`, the `(n, 1) * (-n, -1)` and `(n, -1) * (-n, 1)` terms
cancel identically because `(-n - ω)^2 = (n + ω)^2`! -/
lemma shear_mean_eq_zero {s₀ c₀ rad : ℝ} (N : ℕ) (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (hrad : rad ≤ 1 / 168) (h : WPoly s₀ c₀ rad 1)
    (hj0 : ∀ n s c, h.coeff n 0 s c = 0) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    let u := h.solveL N hs₀ hrad (by omega)
    let v := u.solveL N hs₀ hrad (by omega)
    (h.dPhi.mul v).coeff 0 0 s c = 0 := by
  intro u v
  unfold WPoly.mul
  dsimp only
  -- For each m : ℤ, the sum over l ∈ {-1, 0, 1} simplifies to l = 1 and l = -1!
  have hIcc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
  have hterm : ∀ m : ℤ, ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      h.dPhi.coeff m l s c * v.coeff (0 - m) (0 - l) s c =
      (2 * Complex.I * h.coeff m 1 s c) *
        (h.coeff (-m) (-1) s c / (2 * Complex.I * ((-m : ℂ) - (2 * (N : ℂ) + s))) ^ 2) -
      (2 * Complex.I * h.coeff m (-1) s c) *
        (h.coeff (-m) 1 s c / (2 * Complex.I * ((-m : ℂ) + (2 * (N : ℂ) + s))) ^ 2) := by
    intro m
    have hset : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.sum_insert, Finset.sum_singleton,
      show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      or_self, not_false_eq_true, zero_sub, neg_neg, neg_zero]
    simp only [WPoly.dPhi, u, v, WPoly.solveL, hj0, mul_zero,
      show ¬(-m = 0 ∧ (-1 : ℤ) = 0) by omega, show ¬(-m = 0 ∧ (1 : ℤ) = 0) by omega,
      ↓reduceIte, Int.cast_neg, Int.cast_one, div_div, ← sq]
    ring
  simp_rw [hterm]
  -- Both halves are summable!
  let f₁ : ℤ → ℂ := fun m =>
    (2 * Complex.I * h.coeff m 1 s c) *
      (h.coeff (-m) (-1) s c / (2 * Complex.I * ((-m : ℂ) - (2 * (N : ℂ) + s))) ^ 2)
  let f₂ : ℤ → ℂ := fun m =>
    (2 * Complex.I * h.coeff m (-1) s c) *
      (h.coeff (-m) 1 s c / (2 * Complex.I * ((-m : ℂ) + (2 * (N : ℂ) + s))) ^ 2)
  have hf_sum : ∀ (j₁ j₂ : ℤ), j₁.natAbs ≤ 1 → j₂.natAbs ≤ 1 → j₂ ≠ 0 →
      Summable (fun m : ℤ => (2 * Complex.I * h.coeff m j₁ s c) *
        (h.coeff (-m) j₂ s c / (2 * Complex.I * ((-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s))) ^ 2)) := by
    intro j₁ j₂ hj₁ hj₂ hj₂0
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := h.geom_decay
    refine Summable.of_norm_bounded
      (summable_geom_int (by positivity : 0 ≤ 2 * A * (196 * A)) hq0 hq1) fun m => ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    have hdiv : (1 / 28 : ℝ) ≤ ‖((-m : ℤ) : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖ :=
      smallDivisor_lower_bound hs₀ N hj₂0 (by omega) (ball_subset_ball hrad hs)
    have hdiv' : (1 / 28 : ℝ) ≤ ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖ := by
      simpa [Int.cast_neg] using hdiv
    have h1 : ‖h.coeff m j₁ s c‖ ≤ A * q ^ m.natAbs := (h.maj_bound m j₁ s hs c hc).trans (hd m j₁)
    have h2 : ‖h.coeff (-m) j₂ s c‖ ≤ A :=
      ((h.maj_bound (-m) j₂ s hs c hc).trans (hd (-m) j₂)).trans
        (by have := pow_le_one₀ hq0 hq1.le (n := (-m).natAbs); nlinarith)
    have h3 : ‖h.coeff (-m) j₂ s c‖ / (2 * ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖) ^ 2 ≤ 196 * A := by
      have hden_lb : (1 / 196 : ℝ) ≤ (2 * ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖) ^ 2 := by
        have : (1 / 14 : ℝ) ≤ 2 * ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖ := by linarith
        nlinarith
      calc ‖h.coeff (-m) j₂ s c‖ / (2 * ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖) ^ 2
          ≤ A / (1 / 196) := div_le_div₀ hA h2 (by norm_num) hden_lb
        _ = 196 * A := by ring
    calc 2 * ‖h.coeff m j₁ s c‖ *
          (‖h.coeff (-m) j₂ s c‖ / (2 * ‖(-m : ℂ) + (j₂ : ℂ) * (2 * (N : ℂ) + s)‖) ^ 2)
        ≤ 2 * (A * q ^ m.natAbs) * (196 * A) := by gcongr
      _ = 2 * A * (196 * A) * q ^ m.natAbs := by ring
  have hs1 : Summable f₁ := by
    have := hf_sum 1 (-1) (by decide) (by decide) (by decide)
    exact this.congr fun m => by dsimp only [f₁]; congr 3; push_cast; ring
  have hs2 : Summable f₂ := by
    have := hf_sum (-1) 1 (by decide) (by decide) (by decide)
    exact this.congr fun m => by dsimp only [f₂]; congr 3; push_cast; ring
  change (∑' m : ℤ, (f₁ m - f₂ m)) = 0
  rw [hs1.tsum_sub hs2]
  -- Reindex f₂ by m ↦ -m: f₂ (-m) = f₁ m identically because (m + ω)^2 = (-m - ω)^2!
  have hneg : (∑' m : ℤ, f₂ m) = ∑' m : ℤ, f₁ m := by
    rw [← (Equiv.neg ℤ).tsum_eq f₂]
    congr 1; ext m
    change f₂ (-m) = f₁ m
    dsimp only [f₁, f₂]
    simp only [neg_neg, Int.cast_neg]
    have hsq : (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s))) ^ 2 =
        (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))) ^ 2 := by ring
    rw [hsq]; ring
  rw [hneg, sub_self]

/-! ### 2. Stage-by-Stage Order-6 Averaging Construction -/

/-- The partial averaging solution at stage `q` (`0 ≤ q ≤ 6`) living on disc `rad`. -/
structure AvgData (s₀ c₀ rad : ℝ) where
  Uφ : ZSeries s₀ c₀ rad
  Us : ZSeries s₀ c₀ rad
  Aφ : ℕ → WPoly s₀ c₀ rad 0
  As : ℕ → WPoly s₀ c₀ rad 0

/-- Stage `0` (all zero). -/
noncomputable def avgData0 (s₀ c₀ R₀ : ℝ) : AvgData s₀ c₀ (radQ R₀ 0) where
  Uφ := fun k => WPoly.zero s₀ c₀ (radQ R₀ 0) k
  Us := fun k => WPoly.zero s₀ c₀ (radQ R₀ 0) k
  Aφ := fun _ => WPoly.zero s₀ c₀ (radQ R₀ 0) 0
  As := fun _ => WPoly.zero s₀ c₀ (radQ R₀ 0) 0

/-- Piece 1 of `computeBs`: `h`-Taylor terms at `z`-degree `q - 1`. -/
noncomputable def computeBs1 {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    (h : WPoly s₀ c₀ R₀ 1) (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1))) : WPoly s₀ c₀ (radQ R₀ q) q :=
  let hle : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  let Uφ' := zShrink hle prev.Uφ
  let Us' := zShrink hle prev.Us
  wpolySumRange q fun m =>
    wpolySumRange (m + 1) fun a =>
      if hm : m < q then
        let b := m - a
        have hb : (b : ℝ) * (R₀ / 12) < R₀ := by
          have : (b : ℝ) ≤ 5 := by exact_mod_cast (show b ≤ 5 by omega)
          nlinarith
        have hble : radQ R₀ q ≤ R₀ - (b : ℝ) * (R₀ / 12) := by
          have : (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show b ≤ q by omega)
          unfold radQ; nlinarith
        let h_ab : WPoly s₀ c₀ (radQ R₀ q) 1 :=
          ((iterDPhi a (iterDS (R₀ / 12) (by positivity) b hb h)).shrink hble).smul
            (1 / ((a.factorial * b.factorial : ℕ) : ℝ))
        let monom : WPoly s₀ c₀ (radQ R₀ q) (q - 1) :=
          zMul (zPow Uφ' a) (zPow Us' b) (q - 1)
        wpolyCast (by omega : 1 + (q - 1) = q) (h_ab.mul monom)
      else WPoly.zero s₀ c₀ (radQ R₀ q) q

/-- Piece 2 of `computeBs`: `v₂`-Taylor terms at `z`-degree `q - 2` (for `q ≥ 2`). -/
noncomputable def computeBs2 {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    (v₂ : WPoly s₀ c₀ R₀ 0) (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1))) : WPoly s₀ c₀ (radQ R₀ q) q :=
  let hle : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  let Us' := zShrink hle prev.Us
  if hq2 : 2 ≤ q then
    wpolySumRange (q - 1) fun b =>
      if hb_lt : b < q - 1 then
        have hb : (b : ℝ) * (R₀ / 12) < R₀ := by
          have : (b : ℝ) ≤ 4 := by exact_mod_cast (show b ≤ 4 by omega)
          nlinarith
        have hble : radQ R₀ q ≤ R₀ - (b : ℝ) * (R₀ / 12) := by
          have : (b : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show b ≤ q by omega)
          unfold radQ; nlinarith
        let v_b : WPoly s₀ c₀ (radQ R₀ q) 0 :=
          ((iterDS (R₀ / 12) (by positivity) b hb v₂).shrink hble).smul
            (1 / (b.factorial : ℝ))
        let monom : WPoly s₀ c₀ (radQ R₀ q) (q - 2) := zPow Us' b (q - 2)
        (v_b.mul monom).widenJ (by omega : 0 + (q - 2) ≤ q)
      else WPoly.zero s₀ c₀ (radQ R₀ q) q
  else WPoly.zero s₀ c₀ (radQ R₀ q) q

/-- Piece 3 of `computeBs`: `- ∑_{p < q} ((∂_φ U_p^s) * A_{q-p}^φ + (∂_s U_p^s) * A_{q-p}^s)`. -/
noncomputable def computeBs3 {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1))) : WPoly s₀ c₀ (radQ R₀ q) q :=
  let hle : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  let hR_prev : 0 < radQ R₀ (q - 1) := radQ_pos hR₀ (by omega)
  let hlt : radQ R₀ q < radQ R₀ (q - 1) := radQ_strictAnti hR₀ (by omega)
  let Us' := zShrink hle prev.Us
  let Aφ' : ℕ → WPoly s₀ c₀ (radQ R₀ q) 0 := fun k => (prev.Aφ k).shrink hle
  let As' : ℕ → WPoly s₀ c₀ (radQ R₀ q) 0 := fun k => (prev.As k).shrink hle
  wpolySumRange q fun p =>
    if hp : p < q then
      let t1 := ((Us' p).dPhi.mul (Aφ' (q - p))).widenJ (by omega : p + 0 ≤ q)
      let t2 := (((prev.Us p).dS hR_prev hlt).mul (As' (q - p))).widenJ (by omega : p + 0 ≤ q)
      (t1.add t2).neg
    else WPoly.zero s₀ c₀ (radQ R₀ q) q

/-- Compute `B_q^s` (`J = q`) at stage `q` (`1 ≤ q ≤ 6`) from `prev` (living on `radQ R₀ (q - 1)`). -/
noncomputable def computeBs {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)
    (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1))) : WPoly s₀ c₀ (radQ R₀ q) q :=
  ((computeBs1 hR₀ h q hq1 hq6 prev).add (computeBs2 hR₀ v₂ q hq1 hq6 prev)).add
    (computeBs3 hR₀ q hq1 hq6 prev)

/-- Compute `B_q^φ` (`J = q`) at stage `q` (`1 ≤ q ≤ 6`) from `U_q^s` and `prev`. -/
noncomputable def computeBphi {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀)
    (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1)))
    (Uq_s : WPoly s₀ c₀ (radQ R₀ q) q) : WPoly s₀ c₀ (radQ R₀ q) q :=
  let hle : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  let hR_prev : 0 < radQ R₀ (q - 1) := radQ_pos hR₀ (by omega)
  let hlt : radQ R₀ q < radQ R₀ (q - 1) := radQ_strictAnti hR₀ (by omega)
  let Uφ' := zShrink hle prev.Uφ
  let Aφ' : ℕ → WPoly s₀ c₀ (radQ R₀ q) 0 := fun k => (prev.Aφ k).shrink hle
  let As' : ℕ → WPoly s₀ c₀ (radQ R₀ q) 0 := fun k => (prev.As k).shrink hle
  let cross : WPoly s₀ c₀ (radQ R₀ q) q :=
    wpolySumRange q fun p =>
      if hp : p < q then
        let t1 := ((Uφ' p).dPhi.mul (Aφ' (q - p))).widenJ (by omega : p + 0 ≤ q)
        let t2 := (((prev.Uφ p).dS hR_prev hlt).mul (As' (q - p))).widenJ (by omega : p + 0 ≤ q)
        (t1.add t2).neg
      else WPoly.zero s₀ c₀ (radQ R₀ q) q
  Uq_s.add cross

/-- Advance `AvgData` from stage `q - 1` to stage `q` (`1 ≤ q ≤ 6`). -/
noncomputable def avgStep {s₀ c₀ R₀ : ℝ} (N : ℕ)
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)
    (q : ℕ) (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (prev : AvgData s₀ c₀ (radQ R₀ (q - 1))) : AvgData s₀ c₀ (radQ R₀ q) :=
  let hle : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  let hrad_le : radQ R₀ q ≤ 1 / 168 := (radQ_le_R₀ hR₀ q).trans hR₀_le
  let Bq_s := computeBs hR₀ h v₂ q hq1 hq6 prev
  let Aq_s := Bq_s.mean
  let Uq_s := Bq_s.solveL N hs₀ hrad_le hq6
  let Bq_phi := computeBphi hR₀ q hq1 hq6 prev Uq_s
  let Aq_phi := Bq_phi.mean
  let Uq_phi := Bq_phi.solveL N hs₀ hrad_le hq6
  { Uφ := fun k =>
      if k < q then (prev.Uφ k).shrink hle
      else if hk : k = q then wpolyCast hk.symm Uq_phi
      else WPoly.zero s₀ c₀ (radQ R₀ q) k
    Us := fun k =>
      if k < q then (prev.Us k).shrink hle
      else if hk : k = q then wpolyCast hk.symm Uq_s
      else WPoly.zero s₀ c₀ (radQ R₀ q) k
    Aφ := fun k =>
      if k < q then (prev.Aφ k).shrink hle
      else if k = q then Aq_phi
      else WPoly.zero s₀ c₀ (radQ R₀ q) 0
    As := fun k =>
      if k < q then (prev.As k).shrink hle
      else if k = q then Aq_s
      else WPoly.zero s₀ c₀ (radQ R₀ q) 0 }

/-- Build `AvgData` at stage `m` (`m ≤ 6`) recursively! -/
noncomputable def avgStage {s₀ c₀ R₀ : ℝ} (N : ℕ)
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) :
    (m : ℕ) → (hm : m ≤ 6) → AvgData s₀ c₀ (radQ R₀ m)
  | 0, _ => avgData0 s₀ c₀ R₀
  | q + 1, hq => avgStep N hs₀ hR₀ hR₀_le h v₂ (q + 1) (by omega) hq (avgStage N hs₀ hR₀ hR₀_le h v₂ q (by omega))

/-! ### 3. Structural invariants and uniform `O(η^k)` Wiener norm bounds on `avgStage` -/

section StageProps

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-- At stage `m ≤ 6`, entry `0` and all entries `k > m` are `WPoly.zero` (hence `wnorm = 0` and `eval = 0`). -/
lemma avgStage_zero_support (m : ℕ) (hm : m ≤ 6) :
    ∀ k, k = 0 ∨ m < k →
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Uφ k) = WPoly.zero s₀ c₀ (radQ R₀ m) k ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Us k) = WPoly.zero s₀ c₀ (radQ R₀ m) k ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Aφ k) = WPoly.zero s₀ c₀ (radQ R₀ m) 0 ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).As k) = WPoly.zero s₀ c₀ (radQ R₀ m) 0 := by
  induction m with
  | zero =>
    intro k _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ q ih =>
    intro k hk
    have ihq := ih (by omega)
    dsimp only [avgStage, avgStep]
    rcases hk with rfl | hgt
    · have h0 : 0 < q + 1 := by omega
      simp only [h0, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := ihq 0 (Or.inl rfl)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rw [h3]; rfl
      · rw [h4]; rfl
    · have h1 : ¬(k < q + 1) := by omega
      have h2 : ¬(k = q + 1) := by omega
      simp [h1, h2]

/-- Entries `k ≤ m₁` of `avgStage m₂` (`m₁ ≤ m₂ ≤ 6`) are exact `shrink`s of `avgStage m₁`! -/
lemma avgStage_eval_mono {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ 6) (k : ℕ) (hk : k ≤ m₁)
    (θ φ s c : ℂ) :
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Uφ k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Uφ k).eval θ φ s c ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Us k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Us k).eval θ φ s c ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Aφ k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Aφ k).eval θ φ s c ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).As k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).As k).eval θ φ s c := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ q ih =>
    by_cases hEq : m₁ = q + 1
    · subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
    · have hle : m₁ ≤ q := by omega
      have hlt : k < q + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih hle (by omega)
      dsimp only [avgStage, avgStep]
      simp only [hlt, ↓reduceIte, WPoly.eval_shrink]
      exact ⟨h1, h2, h3, h4⟩

/-- Exact `coeff` agreement between `avgStage m₂` and `avgStage m₁` for `k ≤ m₁ ≤ m₂ ≤ 6`. -/
lemma avgStage_coeff_mono {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (hm₂ : m₂ ≤ 6) (k : ℕ) (hk : k ≤ m₁) :
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Uφ k).coeff =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Uφ k).coeff ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Us k).coeff =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Us k).coeff ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).Aφ k).coeff =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).Aφ k).coeff ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₂ hm₂).As k).coeff =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m₁ (h12.trans hm₂)).As k).coeff := by
  induction m₂ with
  | zero =>
    have : m₁ = 0 := by omega
    subst this; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ q ih =>
    by_cases hEq : m₁ = q + 1
    · subst hEq; exact ⟨rfl, rfl, rfl, rfl⟩
    · have hle : m₁ ≤ q := by omega
      have hlt : k < q + 1 := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih hle (by omega)
      dsimp only [avgStage, avgStep]
      simp only [hlt, ↓reduceIte]
      exact ⟨h1, h2, h3, h4⟩

end StageProps

/-- **Uniform-in-`N` Wiener norm bound**: there exists an explicit constant `C_m ≥ 1` depending
ONLY on `R₀, C_h, C_v, m` (COMPLETELY INDEPENDENT of `N, h, v₂, η`!) such that for EVERY
`N, h, v₂, η ≥ 0` with `h.wnorm ≤ C_h * η` and `v₂.wnorm ≤ C_v * η^2`, every `k : ℕ` has
`Uφ k, Us k, Aφ k, As k` at stage `m ≤ 6` bounded in `wnorm` by `C_m * η^k`! -/
theorem avgStage_wnorm_bound {s₀ c₀ R₀ C_h C_v : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (hCh : 0 ≤ C_h) (hCv : 0 ≤ C_v) :
    ∀ (m : ℕ) (hm : m ≤ 6), ∃ C : ℝ, 1 ≤ C ∧
      ∀ (N : ℕ) (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) {η : ℝ},
        0 ≤ η → h.wnorm ≤ C_h * η → v₂.wnorm ≤ C_v * η ^ 2 →
        ∀ k : ℕ,
          ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Uφ k).wnorm ≤ C * η ^ k ∧
          ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Us k).wnorm ≤ C * η ^ k ∧
          ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Aφ k).wnorm ≤ C * η ^ k ∧
          ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).As k).wnorm ≤ C * η ^ k := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨1, le_refl 1, fun N h v₂ η hη0 _ _ k => ?_⟩
    simp only [avgStage, avgData0, wnorm_wpolyZero, one_mul]
    exact ⟨pow_nonneg hη0 k, pow_nonneg hη0 k, pow_nonneg hη0 k, pow_nonneg hη0 k⟩
  | succ q ih =>
    obtain ⟨Cp, hCp1, hCp_all⟩ := ih (by omega)
    have hCp0 : 0 ≤ Cp := by linarith
    let step : ℝ := R₀ / 12
    have hstep : 0 < step := by dsimp only [step]; positivity
    let invS : ℝ := max 1 (1 / step)
    have hinvS1 : 1 ≤ invS := le_max_left _ _
    have hinvS_ge : 1 / step ≤ invS := le_max_right _ _
    let K_p1 : ℝ := ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) *
      (2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6)
    let K_p2 : ℝ := ((q + 1 : ℕ) : ℝ) * (invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5)
    let K_p3 : ℝ := ((q + 1 : ℕ) : ℝ) * (12 * Cp ^ 2 + invS * Cp ^ 2)
    let K1 : ℝ := K_p1 + K_p2 + K_p3
    let K_cross : ℝ := ((q + 1 : ℕ) : ℝ) * (12 * Cp ^ 2 + invS * Cp ^ 2)
    let K2 : ℝ := 14 * K1 + K_cross
    let Cnew : ℝ := max Cp (14 * K2 + 1)
    have hCnew1 : 1 ≤ Cnew := hCp1.trans (le_max_left _ _)
    have hCp_le : Cp ≤ Cnew := le_max_left _ _
    have h14K2 : 14 * K2 ≤ Cnew := by
      have : 14 * K2 + 1 ≤ Cnew := le_max_right _ _
      linarith
    have h14K1 : 14 * K1 ≤ Cnew := by
      have : 0 ≤ K_cross := by positivity
      dsimp only [K2] at h14K2; linarith
    have hK1_le : K1 ≤ Cnew := by
      have : 0 ≤ K1 := by dsimp only [K1, K_p1, K_p2, K_p3]; positivity
      linarith
    have hK2_le : K2 ≤ Cnew := by
      have : 0 ≤ K2 := by dsimp only [K2, K1, K_p1, K_p2, K_p3, K_cross]; positivity
      linarith
    refine ⟨Cnew, hCnew1, fun N h v₂ η hη0 hh_bd hv_bd k => ?_⟩
    have hCp := hCp_all N h v₂ hη0 hh_bd hv_bd
    let prev := avgStage N hs₀ hR₀ hR₀_le h v₂ q (by omega)
    have hBs_bd : (computeBs hR₀ h v₂ (q + 1) (by omega) hm prev).wnorm ≤ K1 * η ^ (q + 1) := by
      dsimp only [K1]
      unfold computeBs
      refine (WPoly.wnorm_add_le _ _).trans ?_
      refine (add_le_add (WPoly.wnorm_add_le _ _) (le_refl _)).trans ?_
      have h1 : (computeBs1 hR₀ h (q + 1) (by omega) hm prev).wnorm ≤ K_p1 * η ^ (q + 1) := by
        unfold computeBs1; dsimp only
        refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
        calc ∑ m ∈ Finset.range (q + 1), _
            ≤ ∑ _m ∈ Finset.range (q + 1),
                (((q + 1 : ℕ) : ℝ) * (2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1)) := by
              refine Finset.sum_le_sum fun m hm_r => ?_
              have hm_lt : m < q + 1 := Finset.mem_range.mp hm_r
              refine (wnorm_wpolySumRange_le (m + 1) _).trans ?_
              calc ∑ a ∈ Finset.range (m + 1), _
                  ≤ ∑ _a ∈ Finset.range (m + 1),
                      ((2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1)) := by
                    refine Finset.sum_le_sum fun a ha_r => ?_
                    have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha_r)
                    simp only [hm_lt, ↓reduceDIte, wnorm_wpolyCast]
                    refine (WPoly.wnorm_mul_le _ _).trans ?_
                    -- Bound h_ab.wnorm ≤ (2^6 * invS^6 * C_h) * η
                    have hb_lt' : ((m - a : ℕ) : ℝ) * (R₀ / 12) < R₀ := by
                      have : ((m - a : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show m - a ≤ 5 by omega)
                      nlinarith
                    have hble' : radQ R₀ (q + 1) ≤ R₀ - ((m - a : ℕ) : ℝ) * (R₀ / 12) := by
                      have : ((m - a : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (show m - a ≤ q + 1 by omega)
                      unfold radQ; nlinarith
                    have h_ab_bd : (((iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) hb_lt' h)).shrink hble').smul
                        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℝ))).wnorm ≤
                        (2 ^ 6 * invS ^ 6 * C_h) * η := by
                      refine (wnorm_smul_le' _ _).trans ?_
                      have hfac_le : |1 / ((a.factorial * (m - a).factorial : ℕ) : ℝ)| ≤ 1 := by
                        rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
                        exact_mod_cast Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (m - a))
                      have h_iter : (iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) hb_lt' h)).wnorm ≤
                          2 ^ 6 * invS ^ 6 * C_h * η := by
                        have h1' := wnorm_iterDPhi_le a (iterDS (R₀ / 12) (by positivity) (m - a) hb_lt' h)
                        have h2' := wnorm_iterDS_le (R₀ / 12) (by positivity) (m - a) hb_lt' h
                        have h2a : (2 * ((1 : ℕ) : ℝ)) ^ a ≤ (2 : ℝ) ^ 6 := by
                          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show a ≤ 6 by omega)
                        have hinv_b : 1 / (R₀ / 12) ^ (m - a) ≤ invS ^ 6 := by
                          rw [← one_div_pow]
                          exact (pow_le_pow_left₀ (by positivity) hinvS_ge (m - a)).trans
                            (pow_le_pow_right₀ hinvS1 (show m - a ≤ 6 by omega))
                        calc (iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) hb_lt' h)).wnorm
                            ≤ (2 * ((1 : ℕ) : ℝ)) ^ a * (h.wnorm / (R₀ / 12) ^ (m - a)) :=
                              h1'.trans (mul_le_mul_of_nonneg_left h2' (by positivity))
                          _ = (2 * ((1 : ℕ) : ℝ)) ^ a * (1 / (R₀ / 12) ^ (m - a)) * h.wnorm := by ring
                          _ ≤ 2 ^ 6 * invS ^ 6 * (C_h * η) :=
                              mul_le_mul (mul_le_mul h2a hinv_b (by positivity) (by positivity)) hh_bd
                                (WPoly.wnorm_nonneg _) (by positivity)
                          _ = 2 ^ 6 * invS ^ 6 * C_h * η := by ring
                      calc |1 / ((a.factorial * (m - a).factorial : ℕ) : ℝ)| *
                            ((iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) hb_lt' h)).shrink hble').wnorm
                          ≤ 1 * (2 ^ 6 * invS ^ 6 * C_h * η) :=
                            mul_le_mul hfac_le h_iter (WPoly.wnorm_nonneg _) zero_le_one
                        _ = (2 ^ 6 * invS ^ 6 * C_h) * η := by ring
                    -- Bound monom.wnorm ≤ (7 * 7^6 * Cp^6) * η^q
                    have hle_q : radQ R₀ (q + 1) ≤ radQ R₀ q := radQ_anti hR₀ (Nat.le_succ q)
                    have hmon_bd : (zMul (zPow (zShrink hle_q prev.Uφ) a)
                        (zPow (zShrink hle_q prev.Us) (m - a)) (q + 1 - 1)).wnorm ≤
                        (7 * 7 ^ 6 * Cp ^ 6) * η ^ q := by
                      have hUφ_bd : ∀ k, (zShrink hle_q prev.Uφ k).wnorm ≤ Cp * η ^ k :=
                        fun k => (hCp k).1
                      have hUs_bd : ∀ k, (zShrink hle_q prev.Us k).wnorm ≤ Cp * η ^ k :=
                        fun k => (hCp k).2.1
                      have hP_bd : ∀ k, k ≤ q → (zPow (zShrink hle_q prev.Uφ) a k).wnorm ≤
                          (7 : ℝ) ^ a * Cp ^ a * η ^ k := fun k hk =>
                        (wnorm_zPow_le _ hη0 hCp0 hUφ_bd a k).trans <| by
                          have : ((k + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show k + 1 ≤ 7 by omega)
                          gcongr
                      have hQ_bd : ∀ k, k ≤ q → (zPow (zShrink hle_q prev.Us) (m - a) k).wnorm ≤
                          (7 : ℝ) ^ (m - a) * Cp ^ (m - a) * η ^ k := fun k hk =>
                        (wnorm_zPow_le _ hη0 hCp0 hUs_bd (m - a) k).trans <| by
                          have : ((k + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show k + 1 ≤ 7 by omega)
                          gcongr
                      have hqsub : q + 1 - 1 = q := by omega
                      rw [hqsub]
                      unfold zMul
                      refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
                      calc ∑ k ∈ Finset.range (q + 1), _
                          ≤ ∑ _k ∈ Finset.range (q + 1), (7 ^ 6 * Cp ^ 6 * η ^ q) := by
                            refine Finset.sum_le_sum fun k hk => ?_
                            have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                            simp only [hk', ↓reduceDIte, wnorm_wpolyCast]
                            refine (WPoly.wnorm_mul_le _ _).trans ?_
                            have h1' := hP_bd k hk'
                            have h2' := hQ_bd (q - k) (by omega)
                            have hpow7 : (7 : ℝ) ^ a * (7 : ℝ) ^ (m - a) ≤ (7 : ℝ) ^ 6 := by
                              rw [← pow_add, Nat.add_sub_of_le ha_le]
                              exact pow_le_pow_right₀ (by norm_num) (by omega)
                            have hpowC : Cp ^ a * Cp ^ (m - a) ≤ Cp ^ 6 := by
                              rw [← pow_add, Nat.add_sub_of_le ha_le]
                              exact pow_le_pow_right₀ hCp1 (by omega)
                            calc _ ≤ ((7 : ℝ) ^ a * Cp ^ a * η ^ k) * ((7 : ℝ) ^ (m - a) * Cp ^ (m - a) * η ^ (q - k)) :=
                                  mul_le_mul h1' h2' (WPoly.wnorm_nonneg _) (by positivity)
                              _ = ((7 : ℝ) ^ a * (7 : ℝ) ^ (m - a)) * (Cp ^ a * Cp ^ (m - a)) * (η ^ k * η ^ (q - k)) := by ring
                              _ ≤ 7 ^ 6 * Cp ^ 6 * (η ^ k * η ^ (q - k)) := by gcongr
                              _ = 7 ^ 6 * Cp ^ 6 * η ^ q := by rw [← pow_add, Nat.add_sub_of_le hk']
                        _ = ((q + 1 : ℕ) : ℝ) * (7 ^ 6 * Cp ^ 6 * η ^ q) := by
                            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                        _ ≤ (7 * 7 ^ 6 * Cp ^ 6) * η ^ q := by
                            have hq7 : ((q + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show q + 1 ≤ 7 by omega)
                            calc ((q + 1 : ℕ) : ℝ) * (7 ^ 6 * Cp ^ 6 * η ^ q)
                                ≤ 7 * (7 ^ 6 * Cp ^ 6 * η ^ q) :=
                                  mul_le_mul_of_nonneg_right hq7 (by positivity)
                              _ = (7 * 7 ^ 6 * Cp ^ 6) * η ^ q := by ring
                    calc _ ≤ ((2 ^ 6 * invS ^ 6 * C_h) * η) * ((7 * 7 ^ 6 * Cp ^ 6) * η ^ q) :=
                          mul_le_mul h_ab_bd hmon_bd (WPoly.wnorm_nonneg _) (by positivity)
                      _ = (2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1) := by
                          rw [pow_succ]; ring
                _ = ((m + 1 : ℕ) : ℝ) * ((2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1)) := by
                    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                _ ≤ ((q + 1 : ℕ) : ℝ) * (2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1) := by
                    have : ((m + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ q + 1)
                    have hnn : 0 ≤ (2 ^ 6 * invS ^ 6 * C_h) * (7 * 7 ^ 6 * Cp ^ 6) * η ^ (q + 1) := by positivity
                    nlinarith
          _ = K_p1 * η ^ (q + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [K_p1]; ring
      -- Bound Piece 2:
      have h2 : (computeBs2 hR₀ v₂ (q + 1) (by omega) hm prev).wnorm ≤ K_p2 * η ^ (q + 1) := by
        unfold computeBs2; dsimp only
        split_ifs with hq2
        · refine (wnorm_wpolySumRange_le (q + 1 - 1) _).trans ?_
          calc ∑ b ∈ Finset.range (q + 1 - 1), _
              ≤ ∑ _b ∈ Finset.range (q + 1 - 1), ((invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5) * η ^ (q + 1)) := by
                refine Finset.sum_le_sum fun b hb_r => ?_
                have hb_lt : b < q + 1 - 1 := Finset.mem_range.mp hb_r
                simp only [hb_lt, ↓reduceDIte]
                refine (wnorm_widenJ_le _ _).trans <| (WPoly.wnorm_mul_le _ _).trans ?_
                have hb_lt2 : (b : ℝ) * (R₀ / 12) < R₀ := by
                  have : (b : ℝ) ≤ 4 := by exact_mod_cast (show b ≤ 4 by omega)
                  nlinarith
                have hble2 : radQ R₀ (q + 1) ≤ R₀ - (b : ℝ) * (R₀ / 12) := by
                  have : (b : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (show b ≤ q + 1 by omega)
                  unfold radQ; nlinarith
                have hv_b : (((iterDS (R₀ / 12) (by positivity) b hb_lt2 v₂).shrink hble2).smul (1 / (b.factorial : ℝ))).wnorm ≤
                    (invS ^ 5 * C_v) * η ^ 2 := by
                  refine (wnorm_smul_le' _ _).trans ?_
                  have hfac_le : |1 / (b.factorial : ℝ)| ≤ 1 := by
                    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
                    exact_mod_cast Nat.factorial_pos b
                  have hds := wnorm_iterDS_le (R₀ / 12) (by positivity) b hb_lt2 v₂
                  have hinv_b : 1 / (R₀ / 12) ^ b ≤ invS ^ 5 := by
                    rw [← one_div_pow]
                    exact (pow_le_pow_left₀ (by positivity) hinvS_ge b).trans
                      (pow_le_pow_right₀ hinvS1 (show b ≤ 5 by omega))
                  calc |1 / (b.factorial : ℝ)| * ((iterDS (R₀ / 12) (by positivity) b hb_lt2 v₂).shrink hble2).wnorm
                      ≤ 1 * (v₂.wnorm / (R₀ / 12) ^ b) :=
                        mul_le_mul hfac_le hds (WPoly.wnorm_nonneg _) zero_le_one
                    _ = (1 / (R₀ / 12) ^ b) * v₂.wnorm := by ring
                    _ ≤ invS ^ 5 * (C_v * η ^ 2) :=
                        mul_le_mul hinv_b hv_bd (WPoly.wnorm_nonneg _) (by positivity)
                    _ = (invS ^ 5 * C_v) * η ^ 2 := by ring
                have hle_q : radQ R₀ (q + 1) ≤ radQ R₀ q := radQ_anti hR₀ (Nat.le_succ q)
                have hmon : (zPow (zShrink hle_q prev.Us) b (q + 1 - 2)).wnorm ≤
                    7 ^ 5 * Cp ^ 5 * η ^ (q + 1 - 2) := by
                  have hUs_bd : ∀ k, (zShrink hle_q prev.Us k).wnorm ≤ Cp * η ^ k :=
                    fun k => (hCp k).2.1
                  refine (wnorm_zPow_le _ hη0 hCp0 hUs_bd b (q + 1 - 2)).trans ?_
                  have h7 : (((q + 1 - 2) + 1 : ℕ) : ℝ) ^ b ≤ 7 ^ 5 :=
                    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show q + 1 - 2 + 1 ≤ 7 by omega)) b).trans
                      (pow_le_pow_right₀ (by norm_num) (show b ≤ 5 by omega))
                  have hC : Cp ^ b ≤ Cp ^ 5 := pow_le_pow_right₀ hCp1 (show b ≤ 5 by omega)
                  gcongr
                have hpow_eta : η ^ 2 * η ^ (q + 1 - 2) = η ^ (q + 1) := by
                  rw [← pow_add]; congr 1; omega
                calc _ ≤ ((invS ^ 5 * C_v) * η ^ 2) * (7 ^ 5 * Cp ^ 5 * η ^ (q + 1 - 2)) :=
                      mul_le_mul hv_b hmon (WPoly.wnorm_nonneg _) (by positivity)
                  _ = (invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5) * (η ^ 2 * η ^ (q + 1 - 2)) := by ring
                  _ = (invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5) * η ^ (q + 1) := by rw [hpow_eta]
            _ = ((q + 1 - 1 : ℕ) : ℝ) * ((invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5) * η ^ (q + 1)) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ K_p2 * η ^ (q + 1) := by
                dsimp only [K_p2]
                have : ((q + 1 - 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q + 1 - 1 ≤ q + 1)
                have hnn : 0 ≤ (invS ^ 5 * C_v) * (7 ^ 5 * Cp ^ 5) * η ^ (q + 1) := by positivity
                nlinarith
        · rw [wnorm_wpolyZero]; positivity
      -- Bound Piece 3:
      have h3 : (computeBs3 hR₀ (q + 1) (by omega) hm prev).wnorm ≤ K_p3 * η ^ (q + 1) := by
        unfold computeBs3; dsimp only
        refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
        calc ∑ p ∈ Finset.range (q + 1), _
            ≤ ∑ _p ∈ Finset.range (q + 1), ((12 * Cp ^ 2 + invS * Cp ^ 2) * η ^ (q + 1)) := by
              refine Finset.sum_le_sum fun p hp_r => ?_
              have hp_lt : p < q + 1 := Finset.mem_range.mp hp_r
              simp only [hp_lt, ↓reduceDIte, wnorm_neg_eq]
              refine (WPoly.wnorm_add_le _ _).trans ?_
              have hle_q : radQ R₀ (q + 1) ≤ radQ R₀ q := radQ_anti hR₀ (Nat.le_succ q)
              have ht1 : (((zShrink hle_q prev.Us p).dPhi.mul
                  ((prev.Aφ (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1)).wnorm ≤ 12 * Cp ^ 2 * η ^ (q + 1) := by
                refine (wnorm_widenJ_le _ _).trans <| (WPoly.wnorm_mul_le _ _).trans ?_
                have hd := (zShrink hle_q prev.Us p).wnorm_dPhi_le
                have hp_le : 2 * (p : ℝ) ≤ 12 := by
                  have : (p : ℝ) ≤ 6 := by exact_mod_cast (show p ≤ 6 by omega)
                  linarith
                have hA := (hCp (q + 1 - p)).2.2.1
                have hU := (hCp p).2.1
                have hpow : η ^ p * η ^ (q + 1 - p) = η ^ (q + 1) := by rw [← pow_add, Nat.add_sub_of_le hp_lt.le]
                calc _ ≤ (2 * (p : ℝ) * (Cp * η ^ p)) * (Cp * η ^ (q + 1 - p)) :=
                      mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hU (by positivity))) hA
                        (WPoly.wnorm_nonneg _) (by positivity)
                  _ = (2 * (p : ℝ)) * Cp ^ 2 * (η ^ p * η ^ (q + 1 - p)) := by ring
                  _ ≤ 12 * Cp ^ 2 * η ^ (q + 1) := by rw [hpow]; gcongr
              have ht2 : ((((prev.Us p).dS (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (Nat.lt_succ_self q))).mul
                  ((prev.As (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1)).wnorm ≤ invS * Cp ^ 2 * η ^ (q + 1) := by
                refine (wnorm_widenJ_le _ _).trans <| (WPoly.wnorm_mul_le _ _).trans ?_
                have hds := (prev.Us p).wnorm_dS_le (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (Nat.lt_succ_self q))
                have hgap : radQ R₀ q - radQ R₀ (q + 1) = step := radQ_sub_succ R₀ q
                rw [hgap] at hds
                have hA := (hCp (q + 1 - p)).2.2.2
                have hU := (hCp p).2.1
                have hpow : η ^ p * η ^ (q + 1 - p) = η ^ (q + 1) := by rw [← pow_add, Nat.add_sub_of_le hp_lt.le]
                calc _ ≤ (Cp * η ^ p / step) * (Cp * η ^ (q + 1 - p)) :=
                      mul_le_mul (hds.trans (div_le_div_of_nonneg_right hU hstep.le)) hA
                        (WPoly.wnorm_nonneg _) (by positivity)
                  _ = (1 / step) * Cp ^ 2 * (η ^ p * η ^ (q + 1 - p)) := by ring
                  _ ≤ invS * Cp ^ 2 * η ^ (q + 1) := by rw [hpow]; gcongr
              linarith
          _ = K_p3 * η ^ (q + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [K_p3]; ring
      calc (computeBs1 hR₀ h (q + 1) (by omega) hm prev).wnorm +
            (computeBs2 hR₀ v₂ (q + 1) (by omega) hm prev).wnorm +
            (computeBs3 hR₀ (q + 1) (by omega) hm prev).wnorm
          ≤ K_p1 * η ^ (q + 1) + K_p2 * η ^ (q + 1) + K_p3 * η ^ (q + 1) := by linarith
        _ = (K_p1 + K_p2 + K_p3) * η ^ (q + 1) := by ring
    have hBphi_bd : (computeBphi hR₀ (q + 1) (by omega) hm prev
        ((computeBs hR₀ h v₂ (q + 1) (by omega) hm prev).solveL N hs₀
          ((radQ_le_R₀ hR₀ (q + 1)).trans hR₀_le) hm)).wnorm ≤ K2 * η ^ (q + 1) := by
      unfold computeBphi
      dsimp only
      refine (WPoly.wnorm_add_le _ _).trans ?_
      have hu_s : ((computeBs hR₀ h v₂ (q + 1) (by omega) hm prev).solveL N hs₀
          ((radQ_le_R₀ hR₀ (q + 1)).trans hR₀_le) hm).wnorm ≤ 14 * K1 * η ^ (q + 1) :=
        ((computeBs hR₀ h v₂ (q + 1) (by omega) hm prev).wnorm_solveL_le N hs₀ _ hm).trans (by linarith)
      have hle_q : radQ R₀ (q + 1) ≤ radQ R₀ q := radQ_anti hR₀ (Nat.le_succ q)
      have hcross : (wpolySumRange (q + 1) fun p =>
          if hp : p < q + 1 then
            ((((zShrink hle_q prev.Uφ p).dPhi.mul ((prev.Aφ (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1)).add
              ((((prev.Uφ p).dS (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (Nat.lt_succ_self q))).mul
                ((prev.As (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1))).neg
          else WPoly.zero s₀ c₀ (radQ R₀ (q + 1)) (q + 1)).wnorm ≤ K_cross * η ^ (q + 1) := by
        refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
        calc ∑ p ∈ Finset.range (q + 1), _
            ≤ ∑ _p ∈ Finset.range (q + 1), ((12 * Cp ^ 2 + invS * Cp ^ 2) * η ^ (q + 1)) := by
              refine Finset.sum_le_sum fun p hp_r => ?_
              have hp_lt : p < q + 1 := Finset.mem_range.mp hp_r
              simp only [hp_lt, ↓reduceDIte, wnorm_neg_eq]
              refine (WPoly.wnorm_add_le _ _).trans ?_
              have ht1 : (((zShrink hle_q prev.Uφ p).dPhi.mul
                  ((prev.Aφ (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1)).wnorm ≤ 12 * Cp ^ 2 * η ^ (q + 1) := by
                refine (wnorm_widenJ_le _ _).trans <| (WPoly.wnorm_mul_le _ _).trans ?_
                have hd := (zShrink hle_q prev.Uφ p).wnorm_dPhi_le
                have hp_le : 2 * (p : ℝ) ≤ 12 := by
                  have : (p : ℝ) ≤ 6 := by exact_mod_cast (show p ≤ 6 by omega)
                  linarith
                have hA := (hCp (q + 1 - p)).2.2.1
                have hU := (hCp p).1
                have hpow : η ^ p * η ^ (q + 1 - p) = η ^ (q + 1) := by rw [← pow_add, Nat.add_sub_of_le hp_lt.le]
                calc _ ≤ (2 * (p : ℝ) * (Cp * η ^ p)) * (Cp * η ^ (q + 1 - p)) :=
                      mul_le_mul (hd.trans (mul_le_mul_of_nonneg_left hU (by positivity))) hA
                        (WPoly.wnorm_nonneg _) (by positivity)
                  _ = (2 * (p : ℝ)) * Cp ^ 2 * (η ^ p * η ^ (q + 1 - p)) := by ring
                  _ ≤ 12 * Cp ^ 2 * η ^ (q + 1) := by rw [hpow]; gcongr
              have ht2 : ((((prev.Uφ p).dS (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (Nat.lt_succ_self q))).mul
                  ((prev.As (q + 1 - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q + 1)).wnorm ≤ invS * Cp ^ 2 * η ^ (q + 1) := by
                refine (wnorm_widenJ_le _ _).trans <| (WPoly.wnorm_mul_le _ _).trans ?_
                have hds := (prev.Uφ p).wnorm_dS_le (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (Nat.lt_succ_self q))
                have hgap : radQ R₀ q - radQ R₀ (q + 1) = step := radQ_sub_succ R₀ q
                rw [hgap] at hds
                have hA := (hCp (q + 1 - p)).2.2.2
                have hU := (hCp p).1
                have hpow : η ^ p * η ^ (q + 1 - p) = η ^ (q + 1) := by rw [← pow_add, Nat.add_sub_of_le hp_lt.le]
                calc _ ≤ (Cp * η ^ p / step) * (Cp * η ^ (q + 1 - p)) :=
                      mul_le_mul (hds.trans (div_le_div_of_nonneg_right hU hstep.le)) hA
                        (WPoly.wnorm_nonneg _) (by positivity)
                  _ = (1 / step) * Cp ^ 2 * (η ^ p * η ^ (q + 1 - p)) := by ring
                  _ ≤ invS * Cp ^ 2 * η ^ (q + 1) := by rw [hpow]; gcongr
              linarith
          _ = K_cross * η ^ (q + 1) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [K_cross]; ring
      dsimp only [K2]; linarith
    dsimp only [avgStage, avgStep]
    by_cases hlt : k < q + 1
    · simp only [hlt, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := hCp k
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hCp_le (pow_nonneg hη0 k)),
             h2.trans (mul_le_mul_of_nonneg_right hCp_le (pow_nonneg hη0 k)),
             h3.trans (mul_le_mul_of_nonneg_right hCp_le (pow_nonneg hη0 k)),
             h4.trans (mul_le_mul_of_nonneg_right hCp_le (pow_nonneg hη0 k))⟩
    · by_cases heq : k = q + 1
      · subst heq
        simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte, wnorm_wpolyCast]
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ((WPoly.wnorm_solveL_le N hs₀ _ hm _).trans (by linarith)).trans
            (mul_le_mul_of_nonneg_right h14K2 (pow_nonneg hη0 _))
        · exact ((WPoly.wnorm_solveL_le N hs₀ _ hm _).trans (by linarith)).trans
            (mul_le_mul_of_nonneg_right h14K1 (pow_nonneg hη0 _))
        · exact ((wnorm_mean_le _).trans hBphi_bd).trans
            (mul_le_mul_of_nonneg_right hK2_le (pow_nonneg hη0 _))
        · exact ((wnorm_mean_le _).trans hBs_bd).trans
            (mul_le_mul_of_nonneg_right hK1_le (pow_nonneg hη0 _))
      · simp only [hlt, heq, ↓reduceIte, ↓reduceDIte, wnorm_wpolyZero]
        have hnn : 0 ≤ Cnew * η ^ k := mul_nonneg (by linarith) (pow_nonneg hη0 k)
        exact ⟨hnn, hnn, hnn, hnn⟩

section StageExact

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-! ### 4. Exact Formulas at `q = 1` and `q = 2` (`A_1 = 0` and `A_2^s = v₂ + ⟨h_s * u⟩`) -/

private lemma wpolyOne_mul_coeff {rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (n j : ℤ) (s c : ℂ) :
    ((wpolyOne s₀ c₀ rad).mul F).coeff n j s c = F.coeff n j s c := by
  unfold WPoly.mul wpolyOne WPoly.ofHolo0
  dsimp only
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro m hm; simp [hm]

private lemma mul_wpolyOne_coeff {rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (n j : ℤ) (s c : ℂ) :
    (F.mul (wpolyOne s₀ c₀ rad)).coeff n j s c = F.coeff n j s c := by
  unfold WPoly.mul wpolyOne WPoly.ofHolo0
  dsimp only
  rw [tsum_eq_single n]
  · simp only [sub_self, true_and]
    by_cases hj : j.natAbs ≤ J
    · have hmem : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [sub_ne_zero.mpr hlj.symm]
      · intro hnot; exact (hnot hmem).elim
    · have hj_big : J < j.natAbs := by omega
      rw [F.supp n j s c hj_big]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      have : j - l ≠ 0 := by omega
      simp [this]
  · intro m hm
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [sub_ne_zero.mpr (Ne.symm hm)]

private lemma wpolyCast_coeff {rad : ℝ} {J₁ J₂ : ℕ} (hEq : J₁ = J₂) (F : WPoly s₀ c₀ rad J₁)
    (n j : ℤ) (s c : ℂ) : (wpolyCast hEq F).coeff n j s c = F.coeff n j s c := by
  subst hEq; rfl

private lemma wpolySumRange_one_coeff {rad : ℝ} {J : ℕ} (f : ℕ → WPoly s₀ c₀ rad J)
    (n j : ℤ) (s c : ℂ) : (wpolySumRange 1 f).coeff n j s c = (f 0).coeff n j s c := by
  simp [wpolySumRange, WPoly.add, WPoly.zero]

private lemma wpolySumRange_two_coeff {rad : ℝ} {J : ℕ} (f : ℕ → WPoly s₀ c₀ rad J)
    (n j : ℤ) (s c : ℂ) :
    (wpolySumRange 2 f).coeff n j s c = (f 0).coeff n j s c + (f 1).coeff n j s c := by
  simp [wpolySumRange, WPoly.add, WPoly.zero]

/-- At `q = 1`, if `h.coeff 0 0 = 0`, then `A_1^s = 0` and `A_1^φ = 0` identically,
and `U_1^s = h.solveL`, `U_1^φ = U_1^s.solveL`! -/
lemma avgStage_one_exact (hh0 : ∀ s c, h.coeff 0 0 s c = 0) :
    let D1 := avgStage N hs₀ hR₀ hR₀_le h v₂ 1 (by omega)
    let h1 := h.shrink (radQ_le_R₀ hR₀ 1)
    let u := h1.solveL N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega)
    let v := u.solveL N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega)
    (∀ n j s c, (D1.As 1).coeff n j s c = 0) ∧
    (∀ n j s c, (D1.Aφ 1).coeff n j s c = 0) ∧
    (∀ n j s c, (D1.Us 1).coeff n j s c = u.coeff n j s c) ∧
    (∀ n j s c, (D1.Uφ 1).coeff n j s c = v.coeff n j s c) := by
  intro D1 h1 u v
  have hB1s : ∀ n j s c,
      (computeBs hR₀ h v₂ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c =
        h1.coeff n j s c := by
    intro n j s c
    unfold computeBs
    change ((computeBs1 hR₀ h 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c +
        (computeBs2 hR₀ v₂ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c) +
        (computeBs3 hR₀ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c = _
    have hp2 : (computeBs2 hR₀ v₂ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c = 0 := by
      unfold computeBs2; simp [WPoly.zero]
    have hp3 : (computeBs3 hR₀ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c = 0 := by
      unfold computeBs3
      rw [wpolySumRange_one_coeff]
      simp only [Nat.lt_one_iff, ↓reduceDIte, avgData0, WPoly.add, WPoly.zero, WPoly.neg,
        WPoly.widenJ, WPoly.dPhi, WPoly.dS, WPoly.shrink, WPoly.mul, deriv_const, mul_zero,
        Finset.sum_const_zero, tsum_zero, add_zero, neg_zero]
    have hp1 : (computeBs1 hR₀ h 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).coeff n j s c =
        h1.coeff n j s c := by
      unfold computeBs1
      rw [wpolySumRange_one_coeff, wpolySumRange_one_coeff]
      simp only [Nat.lt_one_iff, ↓reduceDIte, Nat.sub_self, wpolyCast_coeff, zPow]
      have hz1 : ∀ n' j', (zMul (zOne s₀ c₀ (radQ R₀ 1)) (zOne s₀ c₀ (radQ R₀ 1)) 0).coeff n' j' s c =
          (wpolyOne s₀ c₀ (radQ R₀ 1)).coeff n' j' s c := fun n' j' => by
        unfold zMul
        rw [wpolySumRange_one_coeff]
        simp only [Nat.le_refl, ↓reduceDIte, wpolyCast_coeff, zOne, wpolyOne_mul_coeff]
        rfl
      have hmul : ∀ (F : WPoly s₀ c₀ (radQ R₀ 1) 1),
          (F.mul (zMul (zOne s₀ c₀ (radQ R₀ 1)) (zOne s₀ c₀ (radQ R₀ 1)) 0)).coeff n j s c =
          F.coeff n j s c := fun F => by
        rw [← mul_wpolyOne_coeff F n j s c]
        unfold WPoly.mul; dsimp only
        congr 1; ext m; refine Finset.sum_congr rfl fun l _ => ?_
        rw [hz1]
      rw [hmul]
      simp [iterDPhi, iterDS, WPoly.smul, WPoly.shrink, h1, Nat.factorial_zero, Nat.cast_one,
        Complex.ofReal_one, one_mul]
    rw [hp1, hp2, hp3]; ring
  have hB1phi : ∀ n j s c,
      (computeBphi hR₀ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)
        ((computeBs hR₀ h v₂ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).solveL N hs₀
          ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega))).coeff n j s c = u.coeff n j s c := by
    intro n j s c
    unfold computeBphi
    change ((computeBs hR₀ h v₂ 1 (by omega) (by omega) (avgData0 s₀ c₀ R₀)).solveL N hs₀
        ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega)).coeff n j s c +
      (wpolySumRange 1 fun p => if hp : p < 1 then _ else WPoly.zero s₀ c₀ (radQ R₀ 1) 1).coeff n j s c = _
    rw [wpolySumRange_one_coeff]
    have hcr : (if hp : (0 : ℕ) < 1 then
        ((((zShrink (radQ_anti hR₀ (by omega)) (avgData0 s₀ c₀ R₀).Uφ 0).dPhi.mul
            (((avgData0 s₀ c₀ R₀).Aφ (1 - 0)).shrink (radQ_anti hR₀ (by omega)))).widenJ (by omega)).add
          (((((avgData0 s₀ c₀ R₀).Uφ 0).dS (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (by omega))).mul
            (((avgData0 s₀ c₀ R₀).As (1 - 0)).shrink (radQ_anti hR₀ (by omega)))).widenJ (by omega))).neg
      else WPoly.zero s₀ c₀ (radQ R₀ 1) 1).coeff n j s c = 0 := by
      simp only [Nat.lt_one_iff, ↓reduceDIte, avgData0, WPoly.add, WPoly.zero, WPoly.neg,
        WPoly.widenJ, WPoly.dPhi, WPoly.dS, WPoly.shrink, WPoly.mul, deriv_const, mul_zero,
        Finset.sum_const_zero, tsum_zero, add_zero, neg_zero]
    rw [hcr, add_zero]
    unfold u WPoly.solveL; dsimp only
    split_ifs
    · rfl
    · rw [hB1s]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n j s c
    dsimp only [D1, avgStage, avgStep]
    simp only [lt_irrefl, ↓reduceIte, WPoly.mean, hB1s]
    split_ifs with h0
    · exact hh0 s c
    · rfl
  · intro n j s c
    dsimp only [D1, avgStage, avgStep]
    simp only [lt_irrefl, ↓reduceIte, WPoly.mean, hB1phi]
    split_ifs with h0
    · simp [u, WPoly.solveL]
    · rfl
  · intro n j s c
    dsimp only [D1, avgStage, avgStep]
    simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte, wpolyCast_coeff]
    unfold u WPoly.solveL; dsimp only
    split_ifs
    · rfl
    · rw [hB1s]
  · intro n j s c
    dsimp only [D1, avgStage, avgStep]
    simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte, wpolyCast_coeff]
    unfold v WPoly.solveL; dsimp only
    split_ifs
    · rfl
    · congr 1; exact hB1phi n j s c

/-- **Exact second-order radial drift formula (`§2b` & `§6a`)**:
When `∀ n s c, h.coeff n 0 s c = 0`, the `(0, 0)` coefficient of `As 2` at stage `6` (or stage `2`)
equals `v₂.coeff 0 0 s c + ((h.dS ...).mul (h.solveL ...)).coeff 0 0 s c`! -/
lemma avgStage_two_As_exact (hj0 : ∀ n s c, h.coeff n 0 s c = 0)
    {s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) (radQ R₀ 6)) (hc : c ∈ ball (c₀ : ℂ) (radQ R₀ 6)) :
    let h1 := h.shrink (radQ_le_R₀ hR₀ 1)
    let h1_s := h.dS hR₀ (show radQ R₀ 1 < R₀ from by unfold radQ; linarith)
    let u := h1.solveL N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega)
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ 6 (by omega)).As 2).coeff 0 0 s c =
      v₂.coeff 0 0 s c + (h1_s.mul u).coeff 0 0 s c := by
  intro h1 h1_s u
  have hmono := (avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show 2 ≤ 6 by omega) (by omega) 2 (le_refl 2)).2.2.2
  rw [congrFun (congrFun (congrFun (congrFun hmono 0) 0) s) c]
  have hh0 : ∀ s c, h.coeff 0 0 s c = 0 := fun s c => hj0 0 s c
  obtain ⟨hA1s, hA1phi, hU1s, hU1phi⟩ := avgStage_one_exact N hs₀ hR₀ hR₀_le h v₂ hh0
  have hD1_0 := avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ 1 (by omega) 0 (Or.inl rfl)
  let D1 := avgStage N hs₀ hR₀ hR₀_le h v₂ 1 (by omega)
  change ((computeBs hR₀ h v₂ 2 (by omega) (by omega) D1).mean).coeff 0 0 s c = _
  simp only [WPoly.mean, and_self, ↓reduceIte]
  unfold computeBs
  change ((computeBs1 hR₀ h 2 (by omega) (by omega) D1).coeff 0 0 s c +
      (computeBs2 hR₀ v₂ 2 (by omega) (by omega) D1).coeff 0 0 s c) +
      (computeBs3 hR₀ 2 (by omega) (by omega) D1).coeff 0 0 s c = _
  -- Piece 3 = 0 because A₁ = 0 and U₀ = 0!
  have hp3 : (computeBs3 hR₀ 2 (by omega) (by omega) D1).coeff 0 0 s c = 0 := by
    unfold computeBs3
    rw [wpolySumRange_two_coeff]
    have h0U : ∀ n j s' c', (D1.Us 0).coeff n j s' c' = 0 := fun n j s' c' => by rw [hD1_0.2.1]; rfl
    simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceDIte,
      WPoly.add, WPoly.neg, WPoly.widenJ, WPoly.dPhi, WPoly.dS, WPoly.shrink, WPoly.mul, zShrink,
      h0U, deriv_const, show 2 - 1 = 1 by rfl,
      show D1.Aφ 1 = (avgStage N hs₀ hR₀ hR₀_le h v₂ 1 (by omega)).Aφ 1 from rfl,
      show D1.As 1 = (avgStage N hs₀ hR₀ hR₀_le h v₂ 1 (by omega)).As 1 from rfl,
      hA1phi, hA1s, mul_zero, zero_mul, Finset.sum_const_zero, tsum_zero, add_zero, neg_zero]
  -- Piece 2 = v₂.coeff 0 0 s c!
  have hp2 : (computeBs2 hR₀ v₂ 2 (by omega) (by omega) D1).coeff 0 0 s c = v₂.coeff 0 0 s c := by
    unfold computeBs2
    simp only [le_refl, ↓reduceDIte, show 2 - 1 = 1 by rfl]
    rw [wpolySumRange_one_coeff]
    simp only [Nat.lt_one_iff, ↓reduceDIte, WPoly.widenJ, zPow]
    change (((((iterDS (R₀ / 12) (by positivity) 0 (by simp [hR₀]) v₂).shrink _).smul
      (1 / (Nat.factorial 0 : ℝ))).mul (wpolyOne s₀ c₀ (radQ R₀ 2)))).coeff 0 0 s c = _
    rw [mul_wpolyOne_coeff]
    simp [iterDS, WPoly.smul, WPoly.shrink, Nat.factorial_zero]
  -- Piece 1 = (h1_s.mul u).coeff 0 0 s c!
  have hp1 : (computeBs1 hR₀ h 2 (by omega) (by omega) D1).coeff 0 0 s c = (h1_s.mul u).coeff 0 0 s c := by
    have hhs_coeff : (h1.dPhi.mul (u.solveL N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega))).coeff 0 0 s c = 0 :=
      shear_mean_eq_zero N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) h1 hj0
        (ball_subset_ball (radQ_anti hR₀ (by omega)) hs) (ball_subset_ball (radQ_anti hR₀ (by omega)) hc)
    have hzOne_mul_1 : ∀ (P : ZSeries s₀ c₀ (radQ R₀ 2)) (n' j' : ℤ),
        (zMul (zOne s₀ c₀ (radQ R₀ 2)) P 1).coeff n' j' s c = (P 1).coeff n' j' s c := by
      intro P n' j'
      unfold zMul
      rw [wpolySumRange_two_coeff]
      simp only [show (0 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ 1 by omega, ↓reduceDIte,
        wpolyCast_coeff]
      change ((wpolyOne s₀ c₀ (radQ R₀ 2)).mul (P 1)).coeff n' j' s c +
        ((WPoly.zero s₀ c₀ (radQ R₀ 2) 1).mul (P 0)).coeff n' j' s c = _
      rw [wpolyOne_mul_coeff]
      have h0 : ((WPoly.zero s₀ c₀ (radQ R₀ 2) 1).mul (P 0)).coeff n' j' s c = 0 := by
        simp [WPoly.mul, WPoly.zero]
      rw [h0, add_zero]
    have hmul_zOne_1 : ∀ (P : ZSeries s₀ c₀ (radQ R₀ 2)) (n' j' : ℤ),
        (zMul P (zOne s₀ c₀ (radQ R₀ 2)) 1).coeff n' j' s c = (P 1).coeff n' j' s c := by
      intro P n' j'
      unfold zMul
      rw [wpolySumRange_two_coeff]
      simp only [show (0 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≤ 1 by omega, ↓reduceDIte,
        wpolyCast_coeff]
      change ((P 0).mul (WPoly.zero s₀ c₀ (radQ R₀ 2) 1)).coeff n' j' s c +
        ((P 1).mul (wpolyOne s₀ c₀ (radQ R₀ 2))).coeff n' j' s c = _
      rw [mul_wpolyOne_coeff]
      have h0 : ((P 0).mul (WPoly.zero s₀ c₀ (radQ R₀ 2) 1)).coeff n' j' s c = 0 := by
        simp [WPoly.mul, WPoly.zero]
      rw [h0, zero_add]
    have hzOne_zOne_1 : ∀ (n' j' : ℤ),
        (zMul (zOne s₀ c₀ (radQ R₀ 2)) (zOne s₀ c₀ (radQ R₀ 2)) 1).coeff n' j' s c = 0 := fun n' j' => by
      rw [hzOne_mul_1]; rfl
    unfold computeBs1
    rw [wpolySumRange_two_coeff, wpolySumRange_one_coeff, wpolySumRange_two_coeff]
    simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceDIte,
      wpolyCast_coeff, Nat.sub_self, show 2 - 1 = 1 by rfl]
    have hle12 : radQ R₀ 2 ≤ radQ R₀ 1 := radQ_anti hR₀ (by omega)
    have hle2_0 : radQ R₀ 2 ≤ R₀ - ((0 : ℕ) : ℝ) * (R₀ / 12) := by unfold radQ; linarith
    have hle2_1 : radQ R₀ 2 ≤ R₀ - ((1 : ℕ) : ℝ) * (R₀ / 12) := by unfold radQ; linarith
    have ht00 : ((((iterDPhi 0 (iterDS (R₀ / 12) (by positivity) 0 (by simp [hR₀]) h)).shrink hle2_0).smul
        (1 / ((Nat.factorial 0 * Nat.factorial 0 : ℕ) : ℝ))).mul
        (zMul (zPow (zShrink hle12 D1.Uφ) 0) (zPow (zShrink hle12 D1.Us) 0) 1)).coeff 0 0 s c = 0 := by
      unfold WPoly.mul; dsimp only
      simp only [zPow, hzOne_zOne_1, mul_zero, Finset.sum_const_zero, tsum_zero]
    have ht10 : ((((iterDPhi 0 (iterDS (R₀ / 12) (by positivity) 1 (by linarith) h)).shrink hle2_1).smul
        (1 / ((Nat.factorial 0 * Nat.factorial 1 : ℕ) : ℝ))).mul
        (zMul (zPow (zShrink hle12 D1.Uφ) 0) (zPow (zShrink hle12 D1.Us) 1) 1)).coeff 0 0 s c =
        (h1_s.mul u).coeff 0 0 s c := by
      unfold WPoly.mul; dsimp only
      congr 1; ext m; refine Finset.sum_congr rfl fun l _ => ?_
      have hl : (((iterDPhi 0 (iterDS (R₀ / 12) (by positivity) 1 (by linarith) h)).shrink hle2_1).smul
          (1 / ((Nat.factorial 0 * Nat.factorial 1 : ℕ) : ℝ))).coeff m l s c = h1_s.coeff m l s c := by
        simp [iterDPhi, iterDS, WPoly.smul, WPoly.shrink, h1_s, WPoly.dS, Nat.factorial_zero]
      have hr : (zMul (zPow (zShrink hle12 D1.Uφ) 0) (zPow (zShrink hle12 D1.Us) 1) 1).coeff (0 - m) (0 - l) s c =
          u.coeff (0 - m) (0 - l) s c := by
        simp only [zPow]
        rw [hzOne_mul_1, hzOne_mul_1]
        exact hU1s (0 - m) (0 - l) s c
      exact congrArg₂ (· * ·) hl hr
    have ht11 : ((((iterDPhi 1 (iterDS (R₀ / 12) (by positivity) 0 (by simp [hR₀]) h)).shrink hle2_0).smul
        (1 / ((Nat.factorial 1 * Nat.factorial 0 : ℕ) : ℝ))).mul
        (zMul (zPow (zShrink hle12 D1.Uφ) 1) (zPow (zShrink hle12 D1.Us) 0) 1)).coeff 0 0 s c = 0 := by
      rw [← hhs_coeff]
      unfold WPoly.mul; dsimp only
      congr 1; ext m; refine Finset.sum_congr rfl fun l _ => ?_
      have hl : (((iterDPhi 1 (iterDS (R₀ / 12) (by positivity) 0 (by simp [hR₀]) h)).shrink hle2_0).smul
          (1 / ((Nat.factorial 1 * Nat.factorial 0 : ℕ) : ℝ))).coeff m l s c = h1.dPhi.coeff m l s c := by
        simp [iterDPhi, iterDS, WPoly.smul, WPoly.shrink, h1, WPoly.dPhi, Nat.factorial_zero]
      have hr : (zMul (zPow (zShrink hle12 D1.Uφ) 1) (zPow (zShrink hle12 D1.Us) 0) 1).coeff (0 - m) (0 - l) s c =
          (u.solveL N hs₀ ((radQ_le_R₀ hR₀ 1).trans hR₀_le) (by omega)).coeff (0 - m) (0 - l) s c := by
        simp only [zPow]
        rw [hmul_zOne_1, hzOne_mul_1]
        exact hU1phi (0 - m) (0 - l) s c
      exact congrArg₂ (· * ·) hl hr
    rw [ht00, ht10, ht11]; ring
  rw [hp1, hp2, hp3]; ring

end StageExact

end AttractingTori.Proofs.AveragingMain
