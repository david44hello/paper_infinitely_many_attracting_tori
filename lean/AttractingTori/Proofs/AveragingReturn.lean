-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingCore
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.Poly3D
public import AttractingTori.Proofs.HopfPoly
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.AveragingReturn

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex
open AttractingTori.Proofs.SeriesLimits AttractingTori.Proofs.SeriesLimits6a
open AttractingTori.Proofs.AveragingCore AttractingTori.Proofs.ODEFlows

/-!
# Section 2a/c & 6a: Holomorphic Wiener Algebra, Order-6 Averaging, and `2π`-Return Maps

We formalize the holomorphic Wiener algebra `WPoly s₀ c₀ rad J` of finite-`φ`-frequency
trigonometric series `∑_{|j| ≤ J} ∑_{n ∈ ℤ} a_{n, j}(s, c) e^{2i(nθ + jφ)}` on a complex
polydisc `ball (s₀ : ℂ) rad ×ˢ ball (c₀ : ℂ) rad` with summable sup-norm majorants and
fixed-`N` geometric decay in `|n|`.

Using `WPoly`, we build:
1. Submultiplicative algebra operations (`zero`, `add`, `neg`, `sub`, `smul`, `mul`, `dPhi`, `dS`,
   `mean`, `solveL`) with exact Wiener-norm bounds (`wnorm_mul_le`, `wnorm_dPhi_le`, `wnorm_dS_le`,
   `wnorm_solveL_le`).
2. Order-6 homological averaging recursion (`U_1, ..., U_6`, `A_2, ..., A_6`) for a general
   perturbed system `φ' = 2N + s`, `s' = h(θ, φ, s) + v₂(s, c)` (handling BOTH System 1 `polyField3D`
   and System 2 `hopfPolyField` uniformly!).
3. Exact second-order radial drift `A_2^s` matching `altSumN` (System 1) and `singleSumN` (System 2).
4. `O(η^7)` holomorphic defect bound at `z = 1` on a complex `(φ, s, c)` polydisc, yielding
   `O_{C^k}(η^7)` for every `k` via Cauchy estimates.
5. `2π`-return map integration via `ODEFlows` + Gronwall:
   `(x, s) ↦ (x + Ω_N(s, c) + e_N(x, s, c), s + μ F_N(s, c) + f_N(x, s, c))`
   with `Ω_N(s, c) = 2π(2N + s) + O_{C^k}(η^2)`, `F_N → F_alt` (or `F_cot`) in `C^k`,
   and `‖(e_N, f_N)‖_{C^k} = O_k(η^7)`!
-/

/-! ### 1. Geometric decay and `ℤ`-summability helpers -/

lemma summable_geom_int {A q : ℝ} (_hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℤ => A * q ^ n.natAbs) := by
  have hnat : Summable (fun m : ℕ => A * q ^ m) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, ?_⟩
  have h1 : (fun n : ℕ => A * q ^ (-(n : ℤ)).natAbs) = fun n : ℕ => A * q ^ n := by
    ext n; simp
  rw [h1]; exact hnat

/-- Convolution of two geometrically decaying sequences on `ℤ` decays geometrically at a slightly
larger ratio `q' = (1 + max q₁ q₂) / 2 < 1`! -/
lemma conv_geom_decay {A₁ A₂ q₁ q₂ : ℝ} (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ < 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ < 1) :
    let q := max q₁ q₂
    let q' := (1 + q) / 2
    0 ≤ q' ∧ q' < 1 ∧ ∃ C ≥ (0 : ℝ), ∀ n : ℤ,
      (∑' m : ℤ, (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)) ≤ C * q' ^ n.natAbs := by
  intro q q'
  have hq0 : 0 ≤ q := le_trans hq₁0 (le_max_left _ _)
  have hq1 : q < 1 := max_lt hq₁1 hq₂1
  have hq'0 : 0 ≤ q' := by dsimp only [q']; linarith
  have hq'1 : q' < 1 := by dsimp only [q']; linarith
  have hq_lt_q' : q < q' := by dsimp only [q']; linarith
  have hq'_pos : 0 < q' := by dsimp only [q']; linarith
  have hr_lt1 : q / q' < 1 := (div_lt_one hq'_pos).mpr hq_lt_q'
  have hr_nn : 0 ≤ q / q' := div_nonneg hq0 hq'_pos.le
  -- Since |m| + |n - m| ≥ |n| and q ≤ q', q^|m| * q^|n-m| = q^(|m| + |n-m|) ≤ (q/q')^|m| * (q')^|n|?
  -- Wait: if |m| + |n - m| ≥ |n|, then:
  --   q^|m| * q^|n - m| = (q / q')^|m| * (q')^|m| * q^|n - m| ≤ (q / q')^|m| * (q')^(|m| + |n - m|) ≤ (q / q')^|m| * (q')^|n|!!
  have hsum_r : Summable (fun m : ℤ => (q / q') ^ m.natAbs) := by
    simpa using summable_geom_int zero_le_one hr_nn hr_lt1
  refine ⟨hq'0, hq'1, A₁ * A₂ * (∑' m : ℤ, (q / q') ^ m.natAbs),
    mul_nonneg (mul_nonneg hA₁ hA₂) (tsum_nonneg fun _ => pow_nonneg hr_nn _), fun n => ?_⟩
  have hterm : ∀ m : ℤ, (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) ≤
      (A₁ * A₂ * q' ^ n.natAbs) * (q / q') ^ m.natAbs := by
    intro m
    have hq₁_le : q₁ ^ m.natAbs ≤ q ^ m.natAbs := pow_le_pow_left₀ hq₁0 (le_max_left _ _) _
    have hq₂_le : q₂ ^ (n - m).natAbs ≤ q' ^ (n - m).natAbs :=
      pow_le_pow_left₀ hq₂0 (le_trans (le_max_right _ _) hq_lt_q'.le) _
    have htri : n.natAbs ≤ m.natAbs + (n - m).natAbs := by omega
    have hpow_tri : q' ^ (m.natAbs + (n - m).natAbs) ≤ q' ^ n.natAbs :=
      pow_le_pow_of_le_one hq'0 hq'1.le htri
    have hq_split : q ^ m.natAbs = (q / q') ^ m.natAbs * q' ^ m.natAbs := by
      rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hq'_pos)]
    calc (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)
        ≤ (A₁ * q ^ m.natAbs) * (A₂ * q' ^ (n - m).natAbs) := by gcongr
      _ = A₁ * A₂ * ((q / q') ^ m.natAbs * (q' ^ m.natAbs * q' ^ (n - m).natAbs)) := by
          rw [hq_split]; ring
      _ = A₁ * A₂ * ((q / q') ^ m.natAbs * q' ^ (m.natAbs + (n - m).natAbs)) := by rw [pow_add]
      _ ≤ A₁ * A₂ * ((q / q') ^ m.natAbs * q' ^ n.natAbs) := by gcongr
      _ = (A₁ * A₂ * q' ^ n.natAbs) * (q / q') ^ m.natAbs := by ring
  have hsum_rhs : Summable (fun m : ℤ => (A₁ * A₂ * q' ^ n.natAbs) * (q / q') ^ m.natAbs) :=
    hsum_r.mul_left _
  have hsum_lhs : Summable (fun m : ℤ => (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hterm hsum_rhs
  calc (∑' m : ℤ, (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs))
      ≤ ∑' m : ℤ, (A₁ * A₂ * q' ^ n.natAbs) * (q / q') ^ m.natAbs := hsum_lhs.tsum_le_tsum hterm hsum_rhs
    _ = (A₁ * A₂ * q' ^ n.natAbs) * (∑' m : ℤ, (q / q') ^ m.natAbs) := tsum_mul_left
    _ = (A₁ * A₂ * ∑' m : ℤ, (q / q') ^ m.natAbs) * q' ^ n.natAbs := by ring

/-! ### 2. The Holomorphic Wiener Polynomial Algebra `WPoly` -/

/-- A finite-`φ`-frequency (`|j| ≤ J`), infinite-`θ`-frequency (`n : ℤ`) holomorphic trigonometric
series `∑_{|j| ≤ J} ∑_{n ∈ ℤ} coeff n j s c * exp (2i (n θ + j φ))` on the complex polydisc
`ball (s₀ : ℂ) rad ×ˢ ball (c₀ : ℂ) rad` with real-valued restriction on real `(θ, φ, s, c)`,
summable majorant `maj`, and fixed-`N` geometric decay in `|n|`. -/
structure WPoly (s₀ c₀ rad : ℝ) (J : ℕ) where
  coeff : ℤ → ℤ → ℂ → ℂ → ℂ
  supp : ∀ n j s c, J < j.natAbs → coeff n j s c = 0
  holo_s : ∀ n j, ∀ c ∈ ball (c₀ : ℂ) rad, DifferentiableOn ℂ (fun s => coeff n j s c) (ball (s₀ : ℂ) rad)
  holo_c : ∀ n j, ∀ s ∈ ball (s₀ : ℂ) rad, DifferentiableOn ℂ (fun c => coeff n j s c) (ball (c₀ : ℂ) rad)
  real_symm : ∀ n j (s c : ℝ), (s : ℂ) ∈ ball (s₀ : ℂ) rad → (c : ℂ) ∈ ball (c₀ : ℂ) rad →
    coeff (-n) (-j) (s : ℂ) (c : ℂ) = starRingEnd ℂ (coeff n j (s : ℂ) (c : ℂ))
  maj : ℤ → ℤ → ℝ
  maj_nonneg : ∀ n j, 0 ≤ maj n j
  maj_supp : ∀ n j, J < j.natAbs → maj n j = 0
  maj_bound : ∀ n j, ∀ s ∈ ball (s₀ : ℂ) rad, ∀ c ∈ ball (c₀ : ℂ) rad, ‖coeff n j s c‖ ≤ maj n j
  geom_decay : ∃ A q : ℝ, 0 ≤ A ∧ 0 ≤ q ∧ q < 1 ∧ ∀ n j, maj n j ≤ A * q ^ n.natAbs

namespace WPoly

variable {s₀ c₀ rad : ℝ} {J J₁ J₂ : ℕ}

/-- The Wiener norm `∑' n : ℤ, ∑ j ∈ Icc (-J) J, F.maj n j`. -/
noncomputable def wnorm (F : WPoly s₀ c₀ rad J) : ℝ :=
  ∑' n : ℤ, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j

lemma summable_maj_sum (F : WPoly s₀ c₀ rad J) :
    Summable (fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) := by
  obtain ⟨A, q, hA, hq0, hq1, hdec⟩ := F.geom_decay
  let cardJ : ℝ := ((Finset.Icc (-(J : ℤ)) (J : ℤ)).card : ℝ)
  have hsum_bd : Summable (fun n : ℤ => (cardJ * A) * q ^ n.natAbs) :=
    summable_geom_int (mul_nonneg (Nat.cast_nonneg _) hA) hq0 hq1
  refine Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg fun j _ => F.maj_nonneg n j) (fun n => ?_) hsum_bd
  calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j
      ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), A * q ^ n.natAbs := Finset.sum_le_sum fun j _ => hdec n j
    _ = (cardJ * A) * q ^ n.natAbs := by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [cardJ]; ring

lemma wnorm_nonneg (F : WPoly s₀ c₀ rad J) : 0 ≤ F.wnorm :=
  tsum_nonneg fun n => Finset.sum_nonneg fun j _ => F.maj_nonneg n j

/-- Complex evaluation `F.eval θ φ s c = ∑' n, ∑_{|j| ≤ J} coeff n j s c * exp (2i (n θ + j φ))`. -/
noncomputable def eval (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) : ℂ :=
  ∑' n : ℤ, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
    F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))

/-- Uniform supremum bound on real `θ`, complex strip `|Im φ| ≤ δ_φ`, and polydisc `(s, c)`. -/
lemma norm_eval_le (F : WPoly s₀ c₀ rad J) {δ_φ : ℝ} (_hδ : 0 ≤ δ_φ)
    (θ : ℝ) {φ s c : ℂ} (hφ : |φ.im| ≤ δ_φ)
    (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    ‖F.eval (θ : ℂ) φ s c‖ ≤ Real.exp (2 * (J : ℝ) * δ_φ) * F.wnorm := by
  have hexp_bd : ∀ (n j : ℤ), j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) →
      ‖Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ ≤ Real.exp (2 * (J : ℝ) * δ_φ) := by
    intro n j hj
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj
      exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have h1 : |-2 * (j : ℝ) * φ.im| ≤ 2 * (J : ℝ) * δ_φ := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      gcongr
    exact (le_abs_self _).trans h1
  have hterm : ∀ n : ℤ,
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ ≤
      Real.exp (2 * (J : ℝ) * δ_φ) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j := by
    intro n
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, mul_comm (Real.exp _)]
    exact mul_le_mul (F.maj_bound n j s hs c hc) (hexp_bd n j hj) (norm_nonneg _) (F.maj_nonneg n j)
  have hsum_maj : Summable (fun n : ℤ => Real.exp (2 * (J : ℝ) * δ_φ) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) :=
    F.summable_maj_sum.mul_left _
  calc ‖F.eval (θ : ℂ) φ s c‖
      ≤ ∑' n : ℤ, ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj)
    _ ≤ ∑' n : ℤ, Real.exp (2 * (J : ℝ) * δ_φ) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj).tsum_le_tsum hterm hsum_maj
    _ = Real.exp (2 * (J : ℝ) * δ_φ) * F.wnorm := tsum_mul_left

/-- On real `(θ, φ, s, c)`, `F.eval` has imaginary part `0` (hence is real-valued!). -/
lemma eval_im_eq_zero (F : WPoly s₀ c₀ rad J) (θ φ s c : ℝ)
    (hs : (s : ℂ) ∈ ball (s₀ : ℂ) rad) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) rad) :
    (F.eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
  -- Show starRingEnd ℂ (F.eval θ φ s c) = F.eval θ φ s c by reindexing (n, j) ↦ (-n, -j)!
  have hconj : starRingEnd ℂ (F.eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)) =
      F.eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) := by
    unfold eval
    have hterm_summable : Summable (fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j (s : ℂ) (c : ℂ) * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ)))) := by
      refine Summable.of_norm_bounded (g := fun n => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j)
        F.summable_maj_sum fun n => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_exp]
      have hre : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ))).re = 0 := by
        simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat]; ring
      rw [hre, Real.exp_zero, mul_one]
      exact F.maj_bound n j s hs c hc
    have hconj_tsum : starRingEnd ℂ (∑' n : ℤ, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j (s : ℂ) (c : ℂ) * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ)))) =
      ∑' n : ℤ, starRingEnd ℂ (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j (s : ℂ) (c : ℂ) * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ)))) :=
      (hterm_summable.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).tsum_eq.symm
    rw [hconj_tsum]
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext n
    rw [map_sum]
    have hbij : ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        starRingEnd ℂ (F.coeff (-n) j s c * Complex.exp (2 * Complex.I * (((-n : ℤ) : ℂ) * θ + (j : ℂ) * φ))) =
      ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ)) := by
      refine Finset.sum_bij (fun j _ => -j) (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun a _ b _ h => neg_inj.mp h) (fun j hj => ⟨-j, by rw [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩)
        fun j _ => ?_
      have hsym := F.real_symm n (-j) s c hs hc
      rw [neg_neg] at hsym
      rw [map_mul, hsym, Complex.conj_conj, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_add, map_neg, Complex.conj_ofReal, Complex.conj_I, map_intCast,
        map_ofNat, Int.cast_neg]
      ring
    exact hbij
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Zero `WPoly`. -/
noncomputable def zero (s₀ c₀ rad : ℝ) (J : ℕ) : WPoly s₀ c₀ rad J where
  coeff := fun _ _ _ _ => 0
  supp := fun _ _ _ _ _ => rfl
  holo_s := fun _ _ _ _ => differentiableOn_const 0
  holo_c := fun _ _ _ _ => differentiableOn_const 0
  real_symm := fun _ _ _ _ _ _ => by simp
  maj := fun _ _ => 0
  maj_nonneg := fun _ _ => le_rfl
  maj_supp := fun _ _ _ => rfl
  maj_bound := fun _ _ _ _ _ _ => by simp
  geom_decay := ⟨0, 0, le_rfl, le_rfl, zero_lt_one, fun _ _ => by simp⟩

/-- Addition of `WPoly`s (with `wnorm (F.add G) ≤ F.wnorm + G.wnorm`). -/
noncomputable def add (F G : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad J where
  coeff := fun n j s c => F.coeff n j s c + G.coeff n j s c
  supp := fun n j s c hj => by rw [F.supp n j s c hj, G.supp n j s c hj, add_zero]
  holo_s := fun n j c hc => (F.holo_s n j c hc).add (G.holo_s n j c hc)
  holo_c := fun n j s hs => (F.holo_c n j s hs).add (G.holo_c n j s hs)
  real_symm := fun n j s c hs hc => by rw [F.real_symm n j s c hs hc, G.real_symm n j s c hs hc, map_add]
  maj := fun n j => F.maj n j + G.maj n j
  maj_nonneg := fun n j => add_nonneg (F.maj_nonneg n j) (G.maj_nonneg n j)
  maj_supp := fun n j hj => by rw [F.maj_supp n j hj, G.maj_supp n j hj, add_zero]
  maj_bound := fun n j s hs c hc =>
    (norm_add_le _ _).trans (add_le_add (F.maj_bound n j s hs c hc) (G.maj_bound n j s hs c hc))
  geom_decay := by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    refine ⟨A₁ + A₂, max q₁ q₂, add_nonneg hA₁ hA₂, le_trans hq₁0 (le_max_left _ _), max_lt hq₁1 hq₂1, fun n j => ?_⟩
    have h1 : F.maj n j ≤ A₁ * (max q₁ q₂) ^ n.natAbs :=
      (hd₁ n j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₁0 (le_max_left q₁ q₂) n.natAbs) hA₁)
    have h2 : G.maj n j ≤ A₂ * (max q₁ q₂) ^ n.natAbs :=
      (hd₂ n j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₂0 (le_max_right q₁ q₂) n.natAbs) hA₂)
    linarith

lemma wnorm_add_le (F G : WPoly s₀ c₀ rad J) : (F.add G).wnorm ≤ F.wnorm + G.wnorm := by
  unfold wnorm add
  dsimp only
  simp_rw [Finset.sum_add_distrib]
  rw [F.summable_maj_sum.tsum_add G.summable_maj_sum]

/-- Negation of a `WPoly`. -/
noncomputable def neg (F : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad J where
  coeff := fun n j s c => -F.coeff n j s c
  supp := fun n j s c hj => by rw [F.supp n j s c hj, neg_zero]
  holo_s := fun n j c hc => (F.holo_s n j c hc).neg
  holo_c := fun n j s hs => (F.holo_c n j s hs).neg
  real_symm := fun n j s c hs hc => by rw [F.real_symm n j s c hs hc, map_neg]
  maj := F.maj
  maj_nonneg := F.maj_nonneg
  maj_supp := F.maj_supp
  maj_bound := fun n j s hs c hc => by rw [norm_neg]; exact F.maj_bound n j s hs c hc
  geom_decay := F.geom_decay

/-- Real scalar multiplication of a `WPoly`. -/
noncomputable def smul (r : ℝ) (F : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad J where
  coeff := fun n j s c => (r : ℂ) * F.coeff n j s c
  supp := fun n j s c hj => by rw [F.supp n j s c hj, mul_zero]
  holo_s := fun n j c hc => (differentiableOn_const _).mul (F.holo_s n j c hc)
  holo_c := fun n j s hs => (differentiableOn_const _).mul (F.holo_c n j s hs)
  real_symm := fun n j s c hs hc => by rw [F.real_symm n j s c hs hc, map_mul, Complex.conj_ofReal]
  maj := fun n j => |r| * F.maj n j
  maj_nonneg := fun n j => mul_nonneg (abs_nonneg r) (F.maj_nonneg n j)
  maj_supp := fun n j hj => by rw [F.maj_supp n j hj, mul_zero]
  maj_bound := fun n j s hs c hc => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (F.maj_bound n j s hs c hc) (abs_nonneg r)
  geom_decay := by
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
    exact ⟨|r| * A, q, mul_nonneg (abs_nonneg r) hA, hq0, hq1, fun n j => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd n j) (abs_nonneg r)⟩

/-- Shrink the polydisc radius `rad' ≤ rad` (preserves `wnorm`). -/
noncomputable def shrink (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hr : rad' ≤ rad) : WPoly s₀ c₀ rad' J where
  coeff := F.coeff
  supp := F.supp
  holo_s := fun n j c hc => (F.holo_s n j c (ball_subset_ball hr hc)).mono (ball_subset_ball hr)
  holo_c := fun n j s hs => (F.holo_c n j s (ball_subset_ball hr hs)).mono (ball_subset_ball hr)
  real_symm := fun n j s c hs hc => F.real_symm n j s c (ball_subset_ball hr hs) (ball_subset_ball hr hc)
  maj := F.maj
  maj_nonneg := F.maj_nonneg
  maj_supp := F.maj_supp
  maj_bound := fun n j s hs c hc => F.maj_bound n j s (ball_subset_ball hr hs) c (ball_subset_ball hr hc)
  geom_decay := F.geom_decay

/-- Widen the `φ`-frequency bound `J ≤ J'` (preserves `wnorm`). -/
noncomputable def widenJ (F : WPoly s₀ c₀ rad J) {J' : ℕ} (hJ : J ≤ J') : WPoly s₀ c₀ rad J' where
  coeff := F.coeff
  supp := fun n j s c hj => F.supp n j s c (lt_of_le_of_lt hJ hj)
  holo_s := F.holo_s
  holo_c := F.holo_c
  real_symm := F.real_symm
  maj := F.maj
  maj_nonneg := F.maj_nonneg
  maj_supp := fun n j hj => F.maj_supp n j (lt_of_le_of_lt hJ hj)
  maj_bound := F.maj_bound
  geom_decay := F.geom_decay

lemma wnorm_widenJ (F : WPoly s₀ c₀ rad J) {J' : ℕ} (hJ : J ≤ J') :
    (F.widenJ hJ).wnorm = F.wnorm := by
  unfold wnorm widenJ
  dsimp only
  congr 1; ext n
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hj => ?_
  apply F.maj_supp
  rw [Finset.mem_Icc] at hj
  omega

/-- Partial derivative `∂_φ` of a `WPoly` (`wnorm ≤ 2 J * F.wnorm`). -/
noncomputable def dPhi (F : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad J where
  coeff := fun n j s c => (2 * Complex.I * (j : ℂ)) * F.coeff n j s c
  supp := fun n j s c hj => by rw [F.supp n j s c hj, mul_zero]
  holo_s := fun n j c hc => (differentiableOn_const _).mul (F.holo_s n j c hc)
  holo_c := fun n j s hs => (differentiableOn_const _).mul (F.holo_c n j s hs)
  real_symm := fun n j s c hs hc => by
    rw [F.real_symm n j s c hs hc, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_I, map_intCast, Int.cast_neg]
    ring
  maj := fun n j => 2 * (J : ℝ) * F.maj n j
  maj_nonneg := fun n j => mul_nonneg (by positivity) (F.maj_nonneg n j)
  maj_supp := fun n j hj => by rw [F.maj_supp n j hj, mul_zero]
  maj_bound := fun n j s hs c hc => by
    by_cases hj : J < j.natAbs
    · rw [F.supp n j s c hj, mul_zero, norm_zero, F.maj_supp n j hj, mul_zero]
    · push Not at hj
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_intCast]
      have hj_le : |(j : ℝ)| ≤ (J : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; exact_mod_cast hj
      exact mul_le_mul (by gcongr) (F.maj_bound n j s hs c hc) (norm_nonneg _) (by positivity)
  geom_decay := by
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
    exact ⟨2 * (J : ℝ) * A, q, by positivity, hq0, hq1, fun n j => by
      calc 2 * (J : ℝ) * F.maj n j
          ≤ 2 * (J : ℝ) * (A * q ^ n.natAbs) := mul_le_mul_of_nonneg_left (hd n j) (by positivity)
        _ = 2 * (J : ℝ) * A * q ^ n.natAbs := by ring⟩

lemma wnorm_dPhi_le (F : WPoly s₀ c₀ rad J) : F.dPhi.wnorm ≤ 2 * (J : ℝ) * F.wnorm := by
  unfold wnorm dPhi
  dsimp only
  simp_rw [← Finset.mul_sum]
  exact (tsum_mul_left (a := 2 * (J : ℝ)) (f := fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j)).le

/-- Partial derivative `∂_s` of a `WPoly` on a shrunk disc `rad' < rad`
(`wnorm ≤ F.wnorm / (rad - rad')` by Cauchy's estimate!). -/
noncomputable def dS (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hR : 0 < rad) (hrR : rad' < rad) :
    WPoly s₀ c₀ rad' J where
  coeff := fun n j s c => deriv (fun z => F.coeff n j z c) s
  supp := fun n j s c hj => by
    have heq : (fun z => F.coeff n j z c) = fun _ => 0 := funext fun z => F.supp n j z c hj
    rw [heq]; simp
  holo_s := fun n j c hc =>
    ((F.holo_s n j c (ball_subset_ball hrR.le hc)).deriv isOpen_ball).mono (ball_subset_ball hrR.le)
  holo_c := fun n j s hs => by
    -- By Cauchy integral formula deriv_z f(z, c) = (2πi)⁻¹ ∮ f(w, c) / (w - z)² dw,
    -- which is holomorphic in c! (Or differentiate the uniform limit of difference quotients!)
    -- Cleanest: use TendstoLocallyUniformlyOn.differentiableOn on difference quotients
    --   c ↦ (F.coeff n j (s + 1/(m+1)) c - F.coeff n j s c) * (m + 1) → deriv_s F.coeff n j s c!
    have hs_in : s ∈ ball (s₀ : ℂ) rad := ball_subset_ball hrR.le hs
    have hgap : 0 < rad - dist s (s₀ : ℂ) := sub_pos.mpr (mem_ball.mp hs_in)
    set ρ := (rad - dist s (s₀ : ℂ)) / 2
    have hρ : 0 < ρ := by positivity
    -- For every c ∈ ball c₀ rad', and m large enough that 1/(m+1) < ρ/2:
    -- ‖(f(s+h, c) - f(s, c))/h - f'(s, c)‖ ≤ (M / ρ²) * |h| (uniformly in c ∈ ball c₀ rad'!)
    -- So the holomorphic difference quotients converge UNIFORMLY on ball c₀ rad' to c ↦ deriv_s F.coeff n j s c!
    have hdiff_quot_holo : ∀ᶠ m : ℕ in atTop,
        DifferentiableOn ℂ (fun c => (F.coeff n j (s + (1 / ((m : ℝ) + 1) : ℂ)) c - F.coeff n j s c) * ((m : ℝ) + 1 : ℂ))
          (ball (c₀ : ℂ) rad') := by
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / ρ)
      filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
      have hsmall : (1 : ℝ) / ((m : ℝ) + 1) < ρ := by
        have hm1 : 2 / ρ < (m : ℝ) + 1 := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hm)
        have h1 : 1 / ((m : ℝ) + 1) < ρ / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have := (div_lt_iff₀ hρ).mp hm1; linarith
        linarith
      have hsh_in : s + (1 / ((m : ℝ) + 1) : ℂ) ∈ ball (s₀ : ℂ) rad := by
        rw [mem_ball]
        have h1 : dist (s + (1 / ((m : ℝ) + 1) : ℂ)) s = 1 / ((m : ℝ) + 1) := by
          rw [dist_eq_norm, add_sub_cancel_left]
          have hcast : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) = (1 / ((m : ℝ) + 1) : ℂ) := by push_cast; rfl
          rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hρ_def : ρ = (rad - dist s (s₀ : ℂ)) / 2 := rfl
        linarith [dist_triangle (s + (1 / ((m : ℝ) + 1) : ℂ)) s (s₀ : ℂ), mem_ball.mp hs_in]
      exact (((F.holo_c n j _ hsh_in).mono (ball_subset_ball hrR.le)).sub
        ((F.holo_c n j s hs_in).mono (ball_subset_ball hrR.le))).mul (differentiableOn_const _)
    have hunif : TendstoUniformlyOn
        (fun (m : ℕ) c => (F.coeff n j (s + (1 / ((m : ℝ) + 1) : ℂ)) c - F.coeff n j s c) * ((m : ℝ) + 1 : ℂ))
        (fun c => deriv (fun z => F.coeff n j z c) s) atTop (ball (c₀ : ℂ) rad') := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let B2 : ℝ := F.maj n j * 4 / (ρ / 2) ^ 2 + 1
      have hB2_pos : 0 < B2 := by have := F.maj_nonneg n j; positivity
      obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 / ρ) (B2 / ε))
      refine Filter.eventually_atTop.mpr ⟨M₀, fun (m : ℕ) hm c hc => ?_⟩
      have hmc : c ∈ ball (c₀ : ℂ) rad := ball_subset_ball hrR.le hc
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      let h_r : ℝ := 1 / ((m : ℝ) + 1)
      have hh_pos : 0 < h_r := by dsimp only [h_r]; positivity
      have hm_gt_M₀ : (M₀ : ℝ) < (m : ℝ) + 1 := by
        have : M₀ < m + 1 := Nat.lt_succ_of_le hm
        exact_mod_cast this
      have hh_lt_ρ : h_r < ρ / 2 := by
        have h1 : 4 / ρ < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_trans hM₀ hm_gt_M₀)
        have h2 : 4 < ((m : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp h1
        dsimp only [h_r]; rw [div_lt_div_iff₀ hm_pos two_pos]; linarith
      have hh_eps : B2 * h_r < ε := by
        have h1 : B2 / ε < (m : ℝ) + 1 := lt_of_le_of_lt (le_max_right _ _) (lt_trans hM₀ hm_gt_M₀)
        have h2 : B2 < ((m : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
        dsimp only [h_r]; rw [mul_one_div, div_lt_iff₀ hm_pos]; linarith
      have hball_sub : ball s ρ ⊆ ball (s₀ : ℂ) rad := fun z hz => by
        rw [mem_ball]
        have hρ_def : ρ = (rad - dist s (s₀ : ℂ)) / 2 := rfl
        linarith [dist_triangle z s (s₀ : ℂ), mem_ball.mp hz, mem_ball.mp hs_in]
      have hf_holo : DifferentiableOn ℂ (fun z => F.coeff n j z c) (ball s ρ) :=
        (F.holo_s n j c hmc).mono hball_sub
      have hf_bd : ∀ z ∈ ball s ρ, ‖F.coeff n j z c‖ ≤ F.maj n j := fun z hz =>
        F.maj_bound n j z (hball_sub hz) c hmc
      have hf''_bd : ∀ z ∈ ball s (ρ / 2), ‖deriv (deriv (fun w => F.coeff n j w c)) z‖ ≤ B2 := by
        intro z hz
        have h2 := norm_iteratedDeriv_le_of_holo_ball 2 hρ (by linarith : ρ / 2 < ρ) (F.maj_nonneg n j) hf_holo hf_bd z hz
        rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
        have hmax : (max (1 : ℝ) ((2 : ℕ) : ℝ)) ^ 2 = 4 := by norm_num
        have hgap2 : ρ - ρ / 2 = ρ / 2 := by ring
        rw [hmax, hgap2] at h2
        dsimp only [B2]; linarith
      have hf'_diff : ∀ z ∈ closedBall s h_r, DifferentiableAt ℂ (deriv (fun w => F.coeff n j w c)) z := fun z hz =>
        ((hf_holo.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by
          rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith))))
      have hf'_lip : ∀ z ∈ closedBall s h_r, ‖deriv (fun w => F.coeff n j w c) z - deriv (fun w => F.coeff n j w c) s‖ ≤ B2 * h_r := by
        intro z hz
        have hsub_cl : closedBall s h_r ⊆ ball s (ρ / 2) := fun w hw => by
          rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hw) hh_lt_ρ
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (fun w => F.coeff n j w c))
          (fun w hw => hf'_diff w hw) (fun w hw => hf''_bd w (hsub_cl hw))
          (convex_closedBall s h_r) (mem_closedBall_self hh_pos.le) hz
        exact hmvt.trans (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using mem_closedBall.mp hz) hB2_pos.le)
      -- Now MVT on g(z) = f(z) - f'(s) * z on closedBall s h_r!
      let g : ℂ → ℂ := fun z => F.coeff n j z c - deriv (fun w => F.coeff n j w c) s * z
      have hg_d : ∀ z ∈ closedBall s h_r, HasDerivAt g (deriv (fun w => F.coeff n j w c) z - deriv (fun w => F.coeff n j w c) s) z := by
        intro z hz
        have h1 : DifferentiableAt ℂ (fun w => F.coeff n j w c) z :=
          hf_holo.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)))
        exact h1.hasDerivAt.sub (by simpa using (hasDerivAt_id z).const_mul (deriv (fun w => F.coeff n j w c) s))
      have hmvt_g := Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
        (fun z hz => (hg_d z hz).differentiableAt)
        (fun z hz => by rw [(hg_d z hz).deriv]; exact hf'_lip z hz)
        (convex_closedBall s h_r) (mem_closedBall_self hh_pos.le)
        (mem_closedBall.mpr (by
          rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]))
      have hg_rew : g (s + (h_r : ℂ)) - g s =
          (F.coeff n j (s + (h_r : ℂ)) c - F.coeff n j s c) - deriv (fun w => F.coeff n j w c) s * (h_r : ℂ) := by
        dsimp only [g]; ring
      rw [hg_rew, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos] at hmvt_g
      rw [dist_eq_norm, norm_sub_rev]
      have hcast_hr : (h_r : ℂ) = (1 / ((m : ℝ) + 1) : ℂ) := by dsimp only [h_r]; push_cast; rfl
      have hrew_mul : (F.coeff n j (s + (1 / ((m : ℝ) + 1) : ℂ)) c - F.coeff n j s c) * ((m : ℝ) + 1 : ℂ) -
          deriv (fun z => F.coeff n j z c) s =
          ((F.coeff n j (s + (h_r : ℂ)) c - F.coeff n j s c) - deriv (fun w => F.coeff n j w c) s * (h_r : ℂ)) *
            (((m : ℝ) + 1 : ℝ) : ℂ) := by
        rw [hcast_hr]
        have hne : (((m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
        push_cast at hne ⊢; field_simp [hne]
      rw [hrew_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
      have hmul_le := mul_le_mul_of_nonneg_right hmvt_g hm_pos.le
      have hcancel : h_r * ((m : ℝ) + 1) = 1 := by dsimp only [h_r]; field_simp [ne_of_gt hm_pos]
      calc ‖_‖ * ((m : ℝ) + 1) ≤ (B2 * h_r * h_r) * ((m : ℝ) + 1) := hmul_le
        _ = B2 * h_r * (h_r * ((m : ℝ) + 1)) := by ring
        _ = B2 * h_r := by rw [hcancel, mul_one]
        _ < ε := hh_eps
    exact (hunif.tendstoLocallyUniformlyOn).differentiableOn hdiff_quot_holo isOpen_ball
  real_symm := fun n j s c hs hc => by
    have hs_in : (s : ℂ) ∈ ball (s₀ : ℂ) rad := ball_subset_ball hrR.le hs
    have hc_in : (c : ℂ) ∈ ball (c₀ : ℂ) rad := ball_subset_ball hrR.le hc
    have hd1 : HasDerivAt (fun x : ℝ => F.coeff (-n) (-j) (x : ℂ) (c : ℂ))
        (deriv (fun z => F.coeff (-n) (-j) z (c : ℂ)) (s : ℂ)) s := by
      have h1 := ((F.holo_s (-n) (-j) (c : ℂ) hc_in).differentiableAt (isOpen_ball.mem_nhds hs_in)).hasDerivAt
      exact h1.comp_ofReal
    have hd2 : HasDerivAt (fun x : ℝ => starRingEnd ℂ (F.coeff n j (x : ℂ) (c : ℂ)))
        (starRingEnd ℂ (deriv (fun z => F.coeff n j z (c : ℂ)) (s : ℂ))) s := by
      have h1 := ((F.holo_s n j (c : ℂ) hc_in).differentiableAt (isOpen_ball.mem_nhds hs_in)).hasDerivAt.comp_ofReal
      simpa [Function.comp_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s h1
    have hev : (fun x : ℝ => F.coeff (-n) (-j) (x : ℂ) (c : ℂ)) =ᶠ[𝓝 s]
        (fun x : ℝ => starRingEnd ℂ (F.coeff n j (x : ℂ) (c : ℂ))) := by
      have hopen : IsOpen {x : ℝ | (x : ℂ) ∈ ball (s₀ : ℂ) rad} :=
        isOpen_ball.preimage Complex.continuous_ofReal
      filter_upwards [hopen.mem_nhds hs_in] with x hx
      exact F.real_symm n j x c hx hc_in
    exact (hd2.congr_of_eventuallyEq hev).unique hd1 |>.symm
  maj := fun n j => F.maj n j / (rad - rad')
  maj_nonneg := fun n j => div_nonneg (F.maj_nonneg n j) (sub_nonneg.mpr hrR.le)
  maj_supp := fun n j hj => by rw [F.maj_supp n j hj, zero_div]
  maj_bound := fun n j s hs c hc =>
    norm_deriv_le_of_holo_ball hR hrR (F.maj_nonneg n j)
      (F.holo_s n j c (ball_subset_ball hrR.le hc))
      (fun z hz => F.maj_bound n j z hz c (ball_subset_ball hrR.le hc)) hs
  geom_decay := by
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
    exact ⟨A / (rad - rad'), q, div_nonneg hA (sub_nonneg.mpr hrR.le), hq0, hq1, fun n j => by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (hd n j) (sub_nonneg.mpr hrR.le)⟩

lemma wnorm_dS_le (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hR : 0 < rad) (hrR : rad' < rad) :
    (F.dS hR hrR).wnorm ≤ F.wnorm / (rad - rad') := by
  unfold wnorm dS
  dsimp only
  simp_rw [← Finset.sum_div]
  rw [tsum_div_const]

/-- Mean `(0, 0)` projection of a `WPoly` (`J = 0`, independent of `θ, φ`). -/
noncomputable def mean (F : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad 0 where
  coeff := fun n j s c => if n = 0 ∧ j = 0 then F.coeff 0 0 s c else 0
  supp := fun n j s c hj => by
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  holo_s := fun n j c hc => by
    split_ifs with h
    · exact F.holo_s 0 0 c hc
    · exact differentiableOn_const 0
  holo_c := fun n j s hs => by
    split_ifs with h
    · exact F.holo_c 0 0 s hs
    · exact differentiableOn_const 0
  real_symm := fun n j s c hs hc => by
    by_cases h : n = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simpa using F.real_symm 0 0 s c hs hc
    · simp [h]
  maj := fun n j => if n = 0 ∧ j = 0 then F.maj 0 0 else 0
  maj_nonneg := fun n j => by split_ifs; exact F.maj_nonneg 0 0; exact le_rfl
  maj_supp := fun n j hj => by
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  maj_bound := fun n j s hs c hc => by
    split_ifs
    · exact F.maj_bound 0 0 s hs c hc
    · simp
  geom_decay := ⟨F.maj 0 0, 0, F.maj_nonneg 0 0, le_rfl, zero_lt_one, fun n j => by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · exact mul_nonneg (F.maj_nonneg 0 0) (pow_nonneg le_rfl _)⟩

/-- Homological inverse `(L)^{-1} (F - ⟨F⟩)` for `J ≤ 6`, `s₀ ∈ {13/14, 1/14}`, `rad ≤ 1/168`:
divides each nonzero mode `(n, j)` by `2 i (n + j (2N + s))`, multiplying `wnorm` by at most `14`! -/
noncomputable def solveL (N : ℕ) (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hrad : rad ≤ 1 / 168) (hJ : J ≤ 6)
    (F : WPoly s₀ c₀ rad J) : WPoly s₀ c₀ rad J where
  coeff := fun n j s c =>
    if n = 0 ∧ j = 0 then 0
    else F.coeff n j s c / (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)))
  supp := fun n j s c hj => by
    split_ifs
    · rfl
    · rw [F.supp n j s c hj, zero_div]
  holo_s := fun n j c hc => by
    split_ifs with h0
    · exact differentiableOn_const 0
    · by_cases hj_big : J < j.natAbs
      · have heq : (fun s => F.coeff n j s c / (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)))) =
            fun _ => 0 := funext fun s => by rw [F.supp n j s c hj_big, zero_div]
        rw [heq]; exact differentiableOn_const 0
      · push Not at hj_big
        refine (F.holo_s n j c hc).div ?_ fun s hs => ?_
        · exact (differentiableOn_const _).mul ((differentiableOn_const _).add
            ((differentiableOn_const _).mul ((differentiableOn_const _).add differentiableOn_id)))
        · have hdiv_pos : (1 / 28 : ℝ) ≤ ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := by
            by_cases hj0 : j = 0
            · subst hj0
              have hn0 : n ≠ 0 := fun hn => h0 ⟨hn, rfl⟩
              exact le_trans (by norm_num : (1 / 28 : ℝ) ≤ 1) (by simpa using smallDivisor_j_zero hn0 N s)
            · exact smallDivisor_lower_bound hs₀ N hj0 (le_trans hj_big hJ) (ball_subset_ball hrad hs)
          intro hzero
          have hnorm0 : ‖2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s))‖ = 0 := by rw [hzero, norm_zero]
          rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hnorm0
          linarith
  holo_c := fun n j s hs => by
    split_ifs
    · exact differentiableOn_const 0
    · exact (F.holo_c n j s hs).div_const _
  real_symm := fun n j s c hs hc => by
    by_cases h0 : n = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have h0' : ¬(-n = 0 ∧ -j = 0) := fun ⟨hn, hj⟩ => h0 ⟨neg_eq_zero.mp hn, neg_eq_zero.mp hj⟩
      simp only [h0, h0', ↓reduceIte, map_div₀, map_mul, map_add, map_ofNat, Complex.conj_I,
        map_intCast, map_natCast, Complex.conj_ofReal, F.real_symm n j s c hs hc, Int.cast_neg]
      congr 1; ring
  maj := fun n j => if n = 0 ∧ j = 0 then 0 else 14 * F.maj n j
  maj_nonneg := fun n j => by split_ifs; exact le_rfl; exact mul_nonneg (by norm_num) (F.maj_nonneg n j)
  maj_supp := fun n j hj => by split_ifs; rfl; rw [F.maj_supp n j hj, mul_zero]
  maj_bound := fun n j s hs c hc => by
    split_ifs with h0
    · simp
    · by_cases hj_big : J < j.natAbs
      · rw [F.supp n j s c hj_big, zero_div, norm_zero, F.maj_supp n j hj_big, mul_zero]
      · push Not at hj_big
        have hdiv_pos : (1 / 28 : ℝ) ≤ ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := by
          by_cases hj0 : j = 0
          · subst hj0
            have hn0 : n ≠ 0 := fun hn => h0 ⟨hn, rfl⟩
            exact le_trans (by norm_num : (1 / 28 : ℝ) ≤ 1) (by simpa using smallDivisor_j_zero hn0 N s)
          · exact smallDivisor_lower_bound hs₀ N hj0 (le_trans hj_big hJ) (ball_subset_ball hrad hs)
        rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        calc ‖F.coeff n j s c‖ / (2 * ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖)
            ≤ F.maj n j / (2 * (1 / 28)) :=
              div_le_div₀ (F.maj_nonneg n j) (F.maj_bound n j s hs c hc) (by norm_num) (by linarith)
          _ = 14 * F.maj n j := by ring
  geom_decay := by
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
    exact ⟨14 * A, q, by positivity, hq0, hq1, fun n j => by
      split_ifs
      · positivity
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hd n j) (by norm_num)⟩

lemma wnorm_solveL_le (N : ℕ) (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hrad : rad ≤ 1 / 168) (hJ : J ≤ 6)
    (F : WPoly s₀ c₀ rad J) :
    (F.solveL N hs₀ hrad hJ).wnorm ≤ 14 * F.wnorm := by
  unfold wnorm solveL
  dsimp only
  rw [← tsum_mul_left]
  refine (F.solveL N hs₀ hrad hJ).summable_maj_sum.tsum_le_tsum (fun n => ?_) (F.summable_maj_sum.mul_left 14)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact mul_nonneg (by norm_num) (F.maj_nonneg n j)
  · exact le_refl _

/-! ### 3. Uniform convergence of `ℤ`-indexed holomorphic series, `WPoly.mul`, and `eval` calculus -/

/-- Uniform convergence of `∑_{n ∈ Icc (-K) K} f n z` to `∑' n, f n z` under a summable
majorant `M : ℤ → ℝ`. -/
lemma tendstoUniformlyOn_tsum_int {α : Type*} {S : Set α} {f : ℤ → α → ℂ} {M : ℤ → ℝ}
    (hM : Summable M) (hbd : ∀ n z, z ∈ S → ‖f n z‖ ≤ M n) :
    TendstoUniformlyOn (fun K : ℕ => fun z => ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z)
      (fun z => ∑' n : ℤ, f n z) atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hS : S.Nonempty
  · have hM_nn : ∀ n, 0 ≤ M n := fun n => by
      rcases hS with ⟨z, hz⟩; exact (norm_nonneg _).trans (hbd n z hz)
    have hhas : Filter.Tendsto (fun s : Finset ℤ => ∑ b ∈ s, M b) atTop (nhds (∑' b : ℤ, M b)) :=
      hM.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨s₀, hs₀⟩ := hhas (ε / 2) (half_pos hε)
    let K₀ : ℕ := s₀.sup Int.natAbs
    refine Filter.eventually_atTop.mpr ⟨K₀, fun K hK z hz => ?_⟩
    have hs_sub : s₀ ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) := fun n hn => by
      rw [Finset.mem_Icc]
      have hle : n.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) hn).trans hK
      omega
    have hsum_f : Summable (fun n : ℤ => f n z) :=
      Summable.of_norm_bounded hM (fun n => hbd n z hz)
    have hdiff_eq : (∑' n : ℤ, f n z) - (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z) =
        ∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else f n z := by
      have hfin : ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z =
          ∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then f n z else 0 :=
        (tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun n hn => by simp [hn])).trans
          (Finset.sum_congr rfl fun n hn => by simp [hn]) |>.symm
      have hs1 : Summable (fun n : ℤ => if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then f n z else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun n hn => by simp [hn])
      rw [hfin, ← hsum_f.tsum_sub hs1]
      congr 1; ext n; split_ifs <;> simp
    rw [dist_eq_norm, hdiff_eq]
    have hM_tail_sum : Summable (fun n : ℤ => if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else M n) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact le_rfl; exact hM_nn n)
        (fun n => by split_ifs; exact hM_nn n; exact le_rfl) hM
    have hnorm_sum_tail : Summable (fun n : ℤ => ‖if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else f n z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => by split_ifs; simp; exact hbd n z hz) hM_tail_sum
    have hnorm_le : ‖∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else f n z‖ ≤
        ∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else M n :=
      (norm_tsum_le_tsum_norm hnorm_sum_tail).trans <|
        hnorm_sum_tail.tsum_le_tsum (fun n => by split_ifs; simp; exact hbd n z hz) hM_tail_sum
    have htail_eq : (∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℝ) else M n) =
        (∑' n : ℤ, M n) - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), M n := by
      have hfin : ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), M n =
          ∑' n : ℤ, if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then M n else 0 :=
        (tsum_eq_sum (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun n hn => by simp [hn])).trans
          (Finset.sum_congr rfl fun n hn => by simp [hn]) |>.symm
      have hs1 : Summable (fun n : ℤ => if n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then M n else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(K : ℤ)) (K : ℤ)) (fun n hn => by simp [hn])
      rw [hfin, ← hM.tsum_sub hs1]
      congr 1; ext n; split_ifs <;> simp
    have hdist_K := hs₀ (Finset.Icc (-(K : ℤ)) (K : ℤ)) hs_sub
    rw [Real.dist_eq, abs_sub_comm] at hdist_K
    have hsub_nn : 0 ≤ (∑' n : ℤ, M n) - ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), M n := by
      rw [← htail_eq]; exact tsum_nonneg (fun n => by split_ifs; exact le_rfl; exact hM_nn n)
    rw [abs_of_nonneg hsub_nn] at hdist_K
    linarith
  · exact Filter.Eventually.of_forall fun _ z hz => (hS ⟨z, hz⟩).elim

/-- A `ℤ`-series of holomorphic functions on an open set `S ⊆ ℂ` with summable sup-norm majorant
is holomorphic on `S`, and its derivative is the termwise `ℤ`-series of derivatives. -/
lemma differentiableOn_tsum_int {S : Set ℂ} (hS : IsOpen S) {f : ℤ → ℂ → ℂ} {M : ℤ → ℝ}
    (hM : Summable M) (hf : ∀ n, DifferentiableOn ℂ (f n) S)
    (hbd : ∀ n z, z ∈ S → ‖f n z‖ ≤ M n) :
    DifferentiableOn ℂ (fun z => ∑' n : ℤ, f n z) S := by
  have hunif := tendstoUniformlyOn_tsum_int hM hbd
  refine hunif.tendstoLocallyUniformlyOn.differentiableOn ?_ hS
  exact Filter.Eventually.of_forall fun K =>
    DifferentiableOn.fun_sum fun n _ => hf n

/-- Termwise differentiation of a `ℤ`-series of holomorphic functions on an open set `S ⊆ ℂ`. -/
lemma hasDerivAt_tsum_int {S : Set ℂ} (hS : IsOpen S) {f : ℤ → ℂ → ℂ} {M : ℤ → ℝ}
    (hM : Summable M) (hf : ∀ n, DifferentiableOn ℂ (f n) S)
    (hbd : ∀ n z, z ∈ S → ‖f n z‖ ≤ M n) {z₀ : ℂ} (hz₀ : z₀ ∈ S) :
    HasDerivAt (fun z => ∑' n : ℤ, f n z) (∑' n : ℤ, deriv (f n) z₀) z₀ := by
  have hdiff := differentiableOn_tsum_int hS hM hf hbd
  have hderiv_t := (tendstoUniformlyOn_tsum_int hM hbd).tendstoLocallyUniformlyOn.deriv
    (Filter.Eventually.of_forall fun K => DifferentiableOn.fun_sum fun n _ => hf n) hS
  have hpt : Filter.Tendsto (fun K : ℕ => deriv (fun z => ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z) z₀)
      atTop (nhds (deriv (fun z => ∑' n : ℤ, f n z) z₀)) :=
    hderiv_t.tendsto_at hz₀
  have hterm : ∀ K : ℕ, deriv (fun z => ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z) z₀ =
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), deriv (f n) z₀ := fun K => by
    have hd : HasDerivAt (fun z => ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f n z)
        (∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), deriv (f n) z₀) z₀ :=
      HasDerivAt.fun_sum fun n _ => ((hf n z₀ hz₀).differentiableAt (hS.mem_nhds hz₀)).hasDerivAt
    exact hd.deriv
  simp_rw [hterm] at hpt
  -- By Cauchy on a small ball B(z₀, r) ⊆ S, ‖deriv (f n) z₀‖ ≤ M n / r, so ∑' n, deriv (f n) z₀ converges!
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS z₀ hz₀
  have hM_nn : ∀ n, 0 ≤ M n := fun n => (norm_nonneg _).trans (hbd n z₀ hz₀)
  have hderiv_bd : ∀ n : ℤ, ‖deriv (f n) z₀‖ ≤ M n / (r / 2) := fun n => by
    have := norm_deriv_le_of_holo_ball hr_pos (half_lt_self hr_pos) (hM_nn n)
      ((hf n).mono hr_sub) (fun z hz => hbd n z (hr_sub hz)) (Metric.mem_ball_self (half_pos hr_pos))
    simpa [sub_half] using this
  have hsum_d : Summable (fun n : ℤ => deriv (f n) z₀) :=
    Summable.of_norm_bounded (hM.div_const (r / 2)) hderiv_bd
  have hpt2 : Filter.Tendsto (fun K : ℕ => ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), deriv (f n) z₀)
      atTop (nhds (∑' n : ℤ, deriv (f n) z₀)) := by
    have hu := tendstoUniformlyOn_tsum_int (S := ({z₀} : Set ℂ))
      (f := fun n _ => deriv (f n) z₀) (M := fun n => M n / (r / 2)) (hM.div_const (r / 2))
      (fun n _ _ => hderiv_bd n)
    exact hu.tendsto_at (Set.mem_singleton z₀)
  have heq := tendsto_nhds_unique hpt hpt2
  rw [← heq]
  exact ((hdiff z₀ hz₀).differentiableAt (hS.mem_nhds hz₀)).hasDerivAt

/-- Product (Cauchy convolution) of two `WPoly`s: `J₁ + J₂` modes, submultiplicative `wnorm`! -/
noncomputable def mul {J₁ J₂ : ℕ} (F : WPoly s₀ c₀ rad J₁) (G : WPoly s₀ c₀ rad J₂) :
    WPoly s₀ c₀ rad (J₁ + J₂) where
  coeff := fun n j s c =>
    ∑' m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
      F.coeff m l s c * G.coeff (n - m) (j - l) s c
  supp := fun n j s c hj => by
    have hzero : ∀ m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l s c * G.coeff (n - m) (j - l) s c = 0 := fun m => by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      have hjl : J₂ < (j - l).natAbs := by omega
      rw [G.supp (n - m) (j - l) s c hjl, mul_zero]
    simp [hzero]
  holo_s := fun n j c hc => by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    have hM : Summable (fun m : ℤ => ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)) := by
      have hbound : ∀ m : ℤ, ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) ≤
          (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) * q₁ ^ m.natAbs := fun m => by
        have hq2_le : q₂ ^ (n - m).natAbs ≤ 1 := pow_le_one₀ hq₂0 hq₂1.le
        calc ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)
            ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * 1) := by gcongr
          _ = (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) * q₁ ^ m.natAbs := by ring
      exact Summable.of_nonneg_of_le (fun m => by positivity) hbound
        (summable_geom_int (by positivity) hq₁0 hq₁1)
    refine differentiableOn_tsum_int isOpen_ball hM (fun m => ?_) (fun m s hs => ?_)
    · exact DifferentiableOn.fun_sum fun l _ =>
        (F.holo_s m l c hc).mul (G.holo_s (n - m) (j - l) c hc)
    · refine (norm_sum_le _ _).trans ?_
      have hcard : (Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ)).card = 2 * J₁ + 1 := by
        rw [Int.card_Icc]; omega
      calc ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), ‖F.coeff m l s c * G.coeff (n - m) (j - l) s c‖
          ≤ ∑ _l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_mul]
            exact mul_le_mul ((F.maj_bound m l s hs c hc).trans (hd₁ m l))
              ((G.maj_bound (n - m) (j - l) s hs c hc).trans (hd₂ (n - m) (j - l)))
              (norm_nonneg _) (by positivity)
        _ = ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  holo_c := fun n j s hs => by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    have hM : Summable (fun m : ℤ => ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)) := by
      have hbound : ∀ m : ℤ, ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) ≤
          (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) * q₁ ^ m.natAbs := fun m => by
        have hq2_le : q₂ ^ (n - m).natAbs ≤ 1 := pow_le_one₀ hq₂0 hq₂1.le
        calc ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)
            ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * 1) := by gcongr
          _ = (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) * q₁ ^ m.natAbs := by ring
      exact Summable.of_nonneg_of_le (fun m => by positivity) hbound
        (summable_geom_int (by positivity) hq₁0 hq₁1)
    refine differentiableOn_tsum_int isOpen_ball hM (fun m => ?_) (fun m c hc => ?_)
    · exact DifferentiableOn.fun_sum fun l _ =>
        (F.holo_c m l s hs).mul (G.holo_c (n - m) (j - l) s hs)
    · refine (norm_sum_le _ _).trans ?_
      have hcard : (Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ)).card = 2 * J₁ + 1 := by
        rw [Int.card_Icc]; omega
      calc ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), ‖F.coeff m l s c * G.coeff (n - m) (j - l) s c‖
          ≤ ∑ _l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_mul]
            exact mul_le_mul ((F.maj_bound m l s hs c hc).trans (hd₁ m l))
              ((G.maj_bound (n - m) (j - l) s hs c hc).trans (hd₂ (n - m) (j - l)))
              (norm_nonneg _) (by positivity)
        _ = ((2 * J₁ + 1 : ℕ) : ℝ) * (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  real_symm := fun n j s c hs hc => by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    have hsum : Summable (fun m : ℤ => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l (s : ℂ) (c : ℂ) * G.coeff (n - m) (j - l) (s : ℂ) (c : ℂ)) := by
      refine Summable.of_norm_bounded (summable_geom_int (by positivity : 0 ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) hq₁0 hq₁1) fun m => ?_
      refine (norm_sum_le _ _).trans ?_
      have hcard : (Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ)).card = 2 * J₁ + 1 := by rw [Int.card_Icc]; omega
      calc ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), ‖F.coeff m l s c * G.coeff (n - m) (j - l) s c‖
          ≤ ∑ _l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), (A₁ * q₁ ^ m.natAbs) * A₂ := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [norm_mul]
            have hq2_le : q₂ ^ (n - m).natAbs ≤ 1 := pow_le_one₀ hq₂0 hq₂1.le
            exact mul_le_mul ((F.maj_bound m l s hs c hc).trans (hd₁ m l))
              (((G.maj_bound (n - m) (j - l) s hs c hc).trans (hd₂ (n - m) (j - l))).trans (by nlinarith))
              (norm_nonneg _) (by positivity)
        _ = ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂ * q₁ ^ m.natAbs := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hconj : starRingEnd ℂ (∑' m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l (s : ℂ) (c : ℂ) * G.coeff (n - m) (j - l) (s : ℂ) (c : ℂ)) =
      ∑' m : ℤ, starRingEnd ℂ (∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l (s : ℂ) (c : ℂ) * G.coeff (n - m) (j - l) (s : ℂ) (c : ℂ)) :=
      (hsum.hasSum.map Complex.conjCLE Complex.conjCLE.continuous).tsum_eq.symm
    change _ = starRingEnd ℂ _
    rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext m
    rw [map_sum]
    refine (Finset.sum_bij (fun l _ => -l) (fun l hl => by rw [Finset.mem_Icc] at hl ⊢; omega)
      (fun a _ b _ h => neg_inj.mp h) (fun l hl => ⟨-l, by rw [Finset.mem_Icc] at hl ⊢; omega, neg_neg l⟩)
      fun l _ => ?_).symm
    rw [map_mul, ← F.real_symm m l s c hs hc, ← G.real_symm (n - m) (j - l) s c hs hc]
    have hm : -(n - m) = -n - -m := by ring
    have hl' : -(j - l) = -j - -l := by ring
    rw [hm, hl']; rfl
  maj := fun n j =>
    ∑' m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l)
  maj_nonneg := fun n j => tsum_nonneg fun m => Finset.sum_nonneg fun l _ =>
    mul_nonneg (F.maj_nonneg m l) (G.maj_nonneg (n - m) (j - l))
  maj_supp := fun n j hj => by
    have hzero : ∀ m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.maj m l * G.maj (n - m) (j - l) = 0 := fun m => by
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Finset.mem_Icc] at hl
      have hjl : J₂ < (j - l).natAbs := by omega
      rw [G.maj_supp (n - m) (j - l) hjl, mul_zero]
    simp [hzero]
  maj_bound := fun n j s hs c hc => by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    have hmaj_sum : Summable (fun m : ℤ => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.maj m l * G.maj (n - m) (j - l)) := by
      refine Summable.of_nonneg_of_le
        (fun m => Finset.sum_nonneg fun l _ => mul_nonneg (F.maj_nonneg m l) (G.maj_nonneg _ _))
        (fun m => ?_)
        (summable_geom_int (by positivity : 0 ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) hq₁0 hq₁1)
      have hcard : (Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ)).card = 2 * J₁ + 1 := by rw [Int.card_Icc]; omega
      calc ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l)
          ≤ ∑ _l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), (A₁ * q₁ ^ m.natAbs) * A₂ := by
            refine Finset.sum_le_sum fun l _ => ?_
            have hq2_le : q₂ ^ (n - m).natAbs ≤ 1 := pow_le_one₀ hq₂0 hq₂1.le
            exact mul_le_mul (hd₁ m l) ((hd₂ (n - m) (j - l)).trans (by nlinarith))
              (G.maj_nonneg _ _) (by positivity)
        _ = ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂ * q₁ ^ m.natAbs := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hterm_le : ∀ m : ℤ, ‖∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l s c * G.coeff (n - m) (j - l) s c‖ ≤
        ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l) := fun m =>
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (F.maj_bound m l s hs c hc) (G.maj_bound (n - m) (j - l) s hs c hc)
          (norm_nonneg _) (F.maj_nonneg m l)
    have hnorm_sum : Summable (fun m : ℤ => ‖∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l s c * G.coeff (n - m) (j - l) s c‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hmaj_sum
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_le hmaj_sum)
  geom_decay := by
    obtain ⟨A₁, q₁, hA₁, hq₁0, hq₁1, hd₁⟩ := F.geom_decay
    obtain ⟨A₂, q₂, hA₂, hq₂0, hq₂1, hd₂⟩ := G.geom_decay
    obtain ⟨hq'0, hq'1, A', hA', hconv⟩ :=
      conv_geom_decay (by positivity : 0 ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * A₁) hA₂ hq₁0 hq₁1 hq₂0 hq₂1
    refine ⟨A', (1 + max q₁ q₂) / 2, hA', hq'0, hq'1, fun n j => ?_⟩
    have hcard : (Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ)).card = 2 * J₁ + 1 := by rw [Int.card_Icc]; omega
    have hbound : ∀ m : ℤ, (∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l)) ≤
        (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := fun m =>
      calc ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l)
          ≤ ∑ _l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), (A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) :=
            Finset.sum_le_sum fun l _ =>
              mul_le_mul (hd₁ m l) (hd₂ (n - m) (j - l)) (G.maj_nonneg _ _) (by positivity)
        _ = (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
    have hsum_rhs : Summable (fun m : ℤ =>
        (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)) := by
      refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
        (summable_geom_int (by positivity : 0 ≤ ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂) hq₁0 hq₁1)
      have hq2_le : q₂ ^ (n - m).natAbs ≤ 1 := pow_le_one₀ hq₂0 hq₂1.le
      calc (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * q₁ ^ m.natAbs) * (A₂ * q₂ ^ (n - m).natAbs)
          ≤ (((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * q₁ ^ m.natAbs) * (A₂ * 1) := by gcongr
        _ = ((2 * J₁ + 1 : ℕ) : ℝ) * A₁ * A₂ * q₁ ^ m.natAbs := by ring
    have hsum_lhs : Summable (fun m : ℤ => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.maj m l * G.maj (n - m) (j - l)) :=
      Summable.of_nonneg_of_le
        (fun m => Finset.sum_nonneg fun l _ => mul_nonneg (F.maj_nonneg m l) (G.maj_nonneg _ _))
        hbound hsum_rhs
    exact (hsum_lhs.tsum_le_tsum hbound hsum_rhs).trans (hconv n)

/-- Submultiplicativity of the Wiener norm: `(F.mul G).wnorm ≤ F.wnorm * G.wnorm`. -/
lemma wnorm_mul_le {J₁ J₂ : ℕ} (F : WPoly s₀ c₀ rad J₁) (G : WPoly s₀ c₀ rad J₂) :
    (F.mul G).wnorm ≤ F.wnorm * G.wnorm := by
  let a : ℤ → ℝ := fun m => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l
  let b : ℤ → ℝ := fun k => ∑ r ∈ Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ), G.maj k r
  have ha_sum : Summable a := F.summable_maj_sum
  have hb_sum : Summable b := G.summable_maj_sum
  have ha_nn : ∀ m, 0 ≤ a m := fun m => Finset.sum_nonneg fun l _ => F.maj_nonneg m l
  have hb_nn : ∀ k, 0 ≤ b k := fun k => Finset.sum_nonneg fun r _ => G.maj_nonneg k r
  -- For each n, ∑_{|j| ≤ J₁ + J₂} (F.mul G).maj n j = ∑' m, a m * b (n - m)!
  have hinner : ∀ n : ℤ, ∑ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
      (F.mul G).maj n j = ∑' m : ℤ, a m * b (n - m) := by
    intro n
    have hsum_m : ∀ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
        Summable (fun m : ℤ => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
          F.maj m l * G.maj (n - m) (j - l)) := fun j _ => by
      have hbd : ∀ m, (∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l)) ≤
          a m * b (n - m) := fun m => by
        dsimp only [a, b]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hjl : J₂ < (j - l).natAbs
        · rw [G.maj_supp (n - m) (j - l) hjl, mul_zero]
          exact mul_nonneg (F.maj_nonneg m l) (hb_nn _)
        · push Not at hjl
          have hmem : j - l ∈ Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ) := by rw [Finset.mem_Icc]; omega
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun r => G.maj (n - m) r) (fun r _ => G.maj_nonneg _ r) hmem)
            (F.maj_nonneg m l)
      have hab : Summable (fun m : ℤ => a m * b (n - m)) := by
        obtain ⟨B, hB⟩ := hb_sum.norm.tendsto_cofinite_zero.isBoundedUnder_le
        -- Even simpler: b (n - m) ≤ ∑' k, b k = G.wnorm!
        refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nn m) (hb_nn _))
          (fun m => mul_le_mul_of_nonneg_left (hb_sum.le_tsum (n - m) (fun k _ => hb_nn k)) (ha_nn m))
          (ha_sum.mul_right G.wnorm)
      exact Summable.of_nonneg_of_le
        (fun m => Finset.sum_nonneg fun l _ => mul_nonneg (F.maj_nonneg m l) (G.maj_nonneg _ _))
        hbd hab
    change ∑ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
      ∑' m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l * G.maj (n - m) (j - l) = _
    rw [← Summable.tsum_finsetSum hsum_m]
    congr 1; ext m
    rw [Finset.sum_comm]
    dsimp only [a, b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.mem_Icc] at hl
    -- ∑_{j ∈ Icc (-(J₁+J₂)) (J₁+J₂)} G.maj (n-m) (j-l) = ∑_{r ∈ Icc (-J₂) J₂} G.maj (n-m) r
    have hsub : (Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ)).image (fun r => r + l) ⊆
        Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [Finset.mem_Icc] at hr ⊢; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun r _ => by rw [add_sub_cancel_right]
    · intro x _ hx_not
      have hxl : J₂ < (x - l).natAbs := by
        by_contra hle; push Not at hle
        apply hx_not
        exact Finset.mem_image.mpr ⟨x - l, by rw [Finset.mem_Icc]; omega, sub_add_cancel x l⟩
      exact G.maj_supp (n - m) (x - l) hxl
  -- Now sum over n : ℤ via Tonelli on ℤ × ℤ!
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 p.1)
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_right p.2 p.1) }
  have hprod_sum : Summable (fun p : ℤ × ℤ => a p.1 * b (p.2 - p.1)) := by
    have hpair : Summable (fun p : ℤ × ℤ => a p.1 * b p.2) := ha_sum.mul_of_nonneg hb_sum ha_nn hb_nn
    exact (e.summable_iff (f := fun p : ℤ × ℤ => a p.1 * b p.2)).mpr hpair
  have hcomm : (∑' n : ℤ, ∑' m : ℤ, a m * b (n - m)) = ∑' m : ℤ, ∑' n : ℤ, a m * b (n - m) :=
    Summable.tsum_comm' (f := fun m n : ℤ => a m * b (n - m)) hprod_sum
      (fun m => ((Equiv.subRight m).summable_iff.mpr hb_sum).mul_left (a m))
      (fun n => by
        refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha_nn m) (hb_nn _))
          (fun m => mul_le_mul_of_nonneg_left (hb_sum.le_tsum (n - m) (fun k _ => hb_nn k)) (ha_nn m))
          (ha_sum.mul_right G.wnorm))
  unfold wnorm
  simp_rw [hinner]
  rw [hcomm]
  have hshift : ∀ m : ℤ, (∑' n : ℤ, a m * b (n - m)) = a m * ∑' k : ℤ, b k := fun m => by
    rw [tsum_mul_left]; congr 1; exact (Equiv.subRight m).tsum_eq b
  simp_rw [hshift, tsum_mul_right]
  exact le_refl _

private lemma tsum_cauchy_prod_complex (u v : ℤ → ℂ)
    (hu : Summable (fun m => ‖u m‖)) (hv : Summable (fun k => ‖v k‖)) :
    (∑' n : ℤ, ∑' m : ℤ, u m * v (n - m)) = (∑' m : ℤ, u m) * (∑' k : ℤ, v k) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1, p.2 - p.1)
      invFun := fun p => (p.1, p.2 + p.1)
      left_inv := fun p => Prod.ext rfl (sub_add_cancel p.2 p.1)
      right_inv := fun p => Prod.ext rfl (add_sub_cancel_right p.2 p.1) }
  have hpair : Summable (fun p : ℤ × ℤ => ‖u p.1‖ * ‖v p.2‖) :=
    hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod_norm : Summable (fun p : ℤ × ℤ => ‖u p.1 * v (p.2 - p.1)‖) :=
    ((e.summable_iff (f := fun p : ℤ × ℤ => ‖u p.1‖ * ‖v p.2‖)).mpr hpair).congr
      fun p => (norm_mul (u p.1) (v (p.2 - p.1))).symm
  have hprod_sum : Summable (fun p : ℤ × ℤ => u p.1 * v (p.2 - p.1)) := hprod_norm.of_norm
  have hcomm : (∑' n : ℤ, ∑' m : ℤ, u m * v (n - m)) = ∑' m : ℤ, ∑' n : ℤ, u m * v (n - m) :=
    Summable.tsum_comm' (f := fun m n : ℤ => u m * v (n - m)) hprod_sum
      (fun m => ((Equiv.subRight m).summable_iff.mpr hv.of_norm).mul_left (u m))
      (fun n => Summable.of_norm_bounded (hu.mul_right (∑' k, ‖v k‖)) fun m => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hv.le_tsum (n - m) (fun _ _ => norm_nonneg _)) (norm_nonneg _))
  rw [hcomm]
  have hshift : ∀ m : ℤ, (∑' n : ℤ, u m * v (n - m)) = u m * ∑' k : ℤ, v k := fun m => by
    rw [tsum_mul_left]; congr 1; exact (Equiv.subRight m).tsum_eq v
  simp_rw [hshift, tsum_mul_right]

/-- Pointwise evaluation of `F.mul G` equals the product of evaluations! -/
lemma eval_mul {J₁ J₂ : ℕ} (F : WPoly s₀ c₀ rad J₁) (G : WPoly s₀ c₀ rad J₂)
    (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    (F.mul G).eval (θ : ℂ) φ s c = F.eval (θ : ℂ) φ s c * G.eval (θ : ℂ) φ s c := by
  let δ := |φ.im|
  let u : ℤ → ℂ := fun m => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
    F.coeff m l s c * Complex.exp (2 * Complex.I * ((m : ℂ) * (θ : ℂ) + (l : ℂ) * φ))
  let v : ℤ → ℂ := fun k => ∑ r ∈ Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ),
    G.coeff k r s c * Complex.exp (2 * Complex.I * ((k : ℂ) * (θ : ℂ) + (r : ℂ) * φ))
  have hexp_bd : ∀ (J : ℕ) (n j : ℤ), j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) →
      ‖Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ ≤ Real.exp (2 * (J : ℝ) * δ) := by
    intro J n j hj
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj
      exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * δ := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * δ := by gcongr
  have hu_norm : ∀ m : ℤ, ‖u m‖ ≤ Real.exp (2 * (J₁ : ℝ) * δ) * ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ), F.maj m l := by
    intro m
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    exact mul_le_mul (F.maj_bound m l s hs c hc) (hexp_bd J₁ m l hl) (norm_nonneg _) (F.maj_nonneg m l)
  have hv_norm : ∀ k : ℤ, ‖v k‖ ≤ Real.exp (2 * (J₂ : ℝ) * δ) * ∑ r ∈ Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ), G.maj k r := by
    intro k
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    exact mul_le_mul (G.maj_bound k r s hs c hc) (hexp_bd J₂ k r hr) (norm_nonneg _) (G.maj_nonneg k r)
  have hu_sum : Summable (fun m => ‖u m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hu_norm (F.summable_maj_sum.mul_left _)
  have hv_sum : Summable (fun k => ‖v k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hv_norm (G.summable_maj_sum.mul_left _)
  have hinner : ∀ n : ℤ, ∑ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
      (F.mul G).coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)) =
      ∑' m : ℤ, u m * v (n - m) := by
    intro n
    have hsum_m : ∀ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
        Summable (fun m : ℤ => (∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
          F.coeff m l s c * G.coeff (n - m) (j - l) s c) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) := by
      intro j hj
      have hterm_m : Summable (fun m : ℤ => ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
          F.coeff m l s c * G.coeff (n - m) (j - l) s c) := by
        refine Summable.of_norm_bounded (F.summable_maj_sum.mul_right G.wnorm) fun m => ?_
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        have hG_le : G.maj (n - m) (j - l) ≤ G.wnorm := by
          by_cases hjl : J₂ < (j - l).natAbs
          · rw [G.maj_supp _ _ hjl]; exact G.wnorm_nonneg
          · push Not at hjl
            have hmem : j - l ∈ Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ) := by rw [Finset.mem_Icc]; omega
            exact (Finset.single_le_sum (f := fun r => G.maj (n - m) r)
              (fun r _ => G.maj_nonneg _ r) hmem).trans
              (G.summable_maj_sum.le_tsum (n - m) (fun k _ => Finset.sum_nonneg fun r _ => G.maj_nonneg k r))
        exact mul_le_mul (F.maj_bound m l s hs c hc) ((G.maj_bound _ _ s hs c hc).trans hG_le)
          (norm_nonneg _) (F.maj_nonneg m l)
      exact hterm_m.mul_right _
    change ∑ j ∈ Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ),
      (∑' m : ℤ, ∑ l ∈ Finset.Icc (-(J₁ : ℤ)) (J₁ : ℤ),
        F.coeff m l s c * G.coeff (n - m) (j - l) s c) *
      Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)) = _
    simp_rw [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum hsum_m]
    congr 1; ext m
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    dsimp only [u, v]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mul_sum]
    rw [Finset.mem_Icc] at hl
    have hsub : (Finset.Icc (-(J₂ : ℤ)) (J₂ : ℤ)).image (fun r => r + l) ⊆
        Finset.Icc (-((J₁ + J₂ : ℕ) : ℤ)) ((J₁ + J₂ : ℕ) : ℤ) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
      rw [Finset.mem_Icc] at hr ⊢; omega
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun r₁ _ r₂ _ h => add_right_cancel h)]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_sub_cancel_right]
      have hexp : Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + ((r + l : ℤ) : ℂ) * φ)) =
          Complex.exp (2 * Complex.I * ((m : ℂ) * (θ : ℂ) + (l : ℂ) * φ)) *
          Complex.exp (2 * Complex.I * (((n - m : ℤ) : ℂ) * (θ : ℂ) + (r : ℂ) * φ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    · intro x _ hx_not
      have hxl : J₂ < (x - l).natAbs := by
        by_contra hle; push Not at hle
        apply hx_not
        exact Finset.mem_image.mpr ⟨x - l, by rw [Finset.mem_Icc]; omega, sub_add_cancel x l⟩
      rw [G.supp (n - m) (x - l) s c hxl, mul_zero, zero_mul]
  unfold eval
  simp_rw [hinner]
  exact tsum_cauchy_prod_complex u v hu_sum hv_sum

/-! ### 4. Algebraic & derivative identities for `WPoly.eval` -/

lemma eval_zero (θ φ s c : ℂ) : (WPoly.zero s₀ c₀ rad J).eval θ φ s c = 0 := by
  simp [eval, zero]

lemma eval_add (F G : WPoly s₀ c₀ rad J) (θ : ℝ) {φ s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    (F.add G).eval (θ : ℂ) φ s c = F.eval (θ : ℂ) φ s c + G.eval (θ : ℂ) φ s c := by
  have hsum : ∀ (H : WPoly s₀ c₀ rad J), Summable (fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      H.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) := fun H => by
    refine Summable.of_norm_bounded (H.summable_maj_sum.mul_left (Real.exp (2 * (J : ℝ) * |φ.im|))) fun n => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (H.maj_bound n j s hs c hc) ?_ (norm_nonneg _) (H.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
  unfold eval add
  dsimp only
  simp_rw [add_mul, Finset.sum_add_distrib]
  exact (hsum F).tsum_add (hsum G)

lemma eval_neg (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.neg.eval θ φ s c = -F.eval θ φ s c := by
  unfold eval neg
  dsimp only
  simp_rw [neg_mul, Finset.sum_neg_distrib, tsum_neg]

lemma eval_smul (a : ℝ) (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    (F.smul a).eval θ φ s c = (a : ℂ) * F.eval θ φ s c := by
  unfold eval smul
  dsimp only
  simp_rw [mul_assoc, ← Finset.mul_sum, tsum_mul_left]

lemma eval_shrink (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hle : rad' ≤ rad) (θ φ s c : ℂ) :
    (F.shrink hle).eval θ φ s c = F.eval θ φ s c := rfl

lemma eval_widenJ (F : WPoly s₀ c₀ rad J) {J' : ℕ} (hle : J ≤ J') (θ φ s c : ℂ) :
    (F.widenJ hle).eval θ φ s c = F.eval θ φ s c := by
  unfold eval widenJ
  dsimp only
  congr 1; ext n
  have hsub : Finset.Icc (-(J : ℤ)) (J : ℤ) ⊆ Finset.Icc (-(J' : ℤ)) (J' : ℤ) := fun j hj => by
    rw [Finset.mem_Icc] at hj ⊢; omega
  symm
  refine Finset.sum_subset hsub fun j _ hj_not => ?_
  have hj_big : J < j.natAbs := by
    rw [Finset.mem_Icc] at hj_not; omega
  rw [F.supp n j s c hj_big, zero_mul]

lemma eval_mean (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.mean.eval θ φ s c = F.coeff 0 0 s c := by
  unfold eval mean
  dsimp only
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [hn]

/-- Explicit `θ`-derivative series of a `WPoly` (converges absolutely by `geom_decay`). -/
noncomputable def evalDTheta (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) : ℂ :=
  ∑' n : ℤ, ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
    (2 * Complex.I * (n : ℂ)) * F.coeff n j s c *
      Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))

/-- Holomorphicity in `φ` and exact `∂_φ` derivative of `F.eval`. -/
lemma hasDerivAt_eval_phi (F : WPoly s₀ c₀ rad J) (θ : ℝ) (φ : ℂ) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    HasDerivAt (fun z : ℂ => F.eval (θ : ℂ) z s c) (F.dPhi.eval (θ : ℂ) φ s c) φ := by
  let δ := |φ.im| + 1
  have hM : Summable (fun n : ℤ => Real.exp (2 * (J : ℝ) * δ) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) :=
    F.summable_maj_sum.mul_left _
  have hbd : ∀ n : ℤ, ∀ z ∈ ball φ 1,
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.coeff n j s c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * z))‖ ≤
      Real.exp (2 * (J : ℝ) * δ) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j := by
    intro n z hz
    have hz_im : |z.im| ≤ δ := by
      have h1 : |z.im - φ.im| ≤ ‖z - φ‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - φ)
      have h2 : ‖z - φ‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
      have h3 : |z.im| - |φ.im| ≤ |z.im - φ.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (F.maj_bound n j s hs c hc) ?_ (norm_nonneg _) (F.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * z)).re = -2 * (j : ℝ) * z.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * z.im ≤ |-2 * (j : ℝ) * z.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |z.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * δ := by gcongr
  have hd := hasDerivAt_tsum_int (S := ball φ 1) isOpen_ball hM
    (fun n => DifferentiableOn.fun_sum fun j _ =>
      (differentiableOn_const _).mul (Differentiable.differentiableOn <|
        Complex.differentiable_exp.comp ((differentiable_const _).mul
          ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)))))
    hbd (Metric.mem_ball_self zero_lt_one)
  refine hd.congr_deriv ?_
  unfold eval dPhi
  dsimp only
  congr 1; ext n
  have hdt : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * z)))
      (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        2 * Complex.I * (j : ℂ) * F.coeff n j s c *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) φ := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun z : ℂ => 2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * z))
        (2 * Complex.I * (j : ℂ)) φ := by
      have h1 : HasDerivAt (fun z : ℂ => (n : ℂ) * (θ : ℂ) + (j : ℂ) * z) (j : ℂ) φ := by
        simpa using ((hasDerivAt_id φ).const_mul (j : ℂ)).const_add ((n : ℂ) * (θ : ℂ))
      simpa [mul_assoc] using h1.const_mul (2 * Complex.I)
    convert (hlin.cexp.const_mul (F.coeff n j s c)) using 1
    ring
  exact hdt.deriv

/-- Holomorphicity in `s` and exact `∂_s` derivative of `F.eval`. -/
lemma hasDerivAt_eval_s (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hR : 0 < rad) (hrR : rad' < rad)
    (θ : ℝ) (φ : ℂ) {s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad') (hc : c ∈ ball (c₀ : ℂ) rad') :
    HasDerivAt (fun z : ℂ => F.eval (θ : ℂ) φ z c) ((F.dS hR hrR).eval (θ : ℂ) φ s c) s := by
  have hc_big : c ∈ ball (c₀ : ℂ) rad := ball_subset_ball hrR.le hc
  have hM : Summable (fun n : ℤ => Real.exp (2 * (J : ℝ) * |φ.im|) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) :=
    F.summable_maj_sum.mul_left _
  have hbd : ∀ n : ℤ, ∀ z ∈ ball (s₀ : ℂ) rad,
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.coeff n j z c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ ≤
      Real.exp (2 * (J : ℝ) * |φ.im|) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j := by
    intro n z hz
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (F.maj_bound n j z hz c hc_big) ?_ (norm_nonneg _) (F.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
  have hs_big : s ∈ ball (s₀ : ℂ) rad := ball_subset_ball hrR.le hs
  have hd := hasDerivAt_tsum_int (S := ball (s₀ : ℂ) rad) isOpen_ball hM
    (fun n => DifferentiableOn.fun_sum fun j _ =>
      (F.holo_s n j c hc_big).mul (differentiableOn_const _))
    hbd hs_big
  refine hd.congr_deriv ?_
  unfold eval dS
  dsimp only
  congr 1; ext n
  have hdt : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j z c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)))
      (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        deriv (fun z => F.coeff n j z c) s *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) s :=
    HasDerivAt.fun_sum fun j _ =>
      (((F.holo_s n j c hc_big s hs_big).differentiableAt (isOpen_ball.mem_nhds hs_big)).hasDerivAt).mul_const _
  exact hdt.deriv

/-- Holomorphicity of `F.eval` in `c` on `ball c₀ rad`. -/
lemma differentiableOn_eval_c (F : WPoly s₀ c₀ rad J) (θ : ℝ) (φ : ℂ) {s : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) rad) :
    DifferentiableOn ℂ (fun c : ℂ => F.eval (θ : ℂ) φ s c) (ball (c₀ : ℂ) rad) := by
  have hM : Summable (fun n : ℤ => Real.exp (2 * (J : ℝ) * |φ.im|) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) :=
    F.summable_maj_sum.mul_left _
  refine differentiableOn_tsum_int isOpen_ball hM
    (fun n => DifferentiableOn.fun_sum fun j _ => (F.holo_c n j s hs).mul (differentiableOn_const _))
    fun n c hc => ?_
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, mul_comm (Real.exp _)]
  refine mul_le_mul (F.maj_bound n j s hs c hc) ?_ (norm_nonneg _) (F.maj_nonneg n j)
  rw [Complex.norm_exp]
  have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [him]
  apply Real.exp_le_exp.mpr
  have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
    rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
    _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
    _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr

/-- Real-time `θ`-differentiability of `F.eval`: because `F` has `geom_decay`, `F.eval` is
holomorphic in a small strip `|Im θ| < r_θ`, giving exact termwise `HasDerivAt` in `θ`! -/
lemma hasDerivAt_eval_theta (F : WPoly s₀ c₀ rad J) (θ : ℝ) (φ : ℂ) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    HasDerivAt (fun t : ℝ => F.eval (t : ℂ) φ s c) (F.evalDTheta (θ : ℂ) φ s c) θ := by
  obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
  -- Pick r_θ > 0 such that q * exp (2 * r_θ) < 1 (works even if q = 0!).
  let q₁ : ℝ := (1 + q) / 2
  have hq₁_pos : 0 < q₁ := by dsimp only [q₁]; linarith
  have hq₁_lt : q₁ < 1 := by dsimp only [q₁]; linarith
  have hq_le : q ≤ q₁ := by dsimp only [q₁]; linarith
  let r_θ : ℝ := -(Real.log q₁) / 4
  have hr_pos : 0 < r_θ := by
    dsimp only [r_θ]
    have : Real.log q₁ < 0 := Real.log_neg hq₁_pos hq₁_lt
    linarith
  let q₂ : ℝ := q₁ * Real.exp (2 * r_θ)
  have hq₂_eq : q₂ = Real.sqrt q₁ := by
    dsimp only [q₂, r_θ]
    have h1 : 2 * (-Real.log q₁ / 4) = -(Real.log q₁ * (1 / 2 : ℝ)) := by ring
    rw [h1, Real.exp_neg, ← Real.rpow_def_of_pos hq₁_pos, Real.sqrt_eq_rpow]
    have hpow : q₁ ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hq₁_pos _)
    rw [← div_eq_mul_inv, div_eq_iff hpow, ← Real.rpow_add hq₁_pos]
    norm_num
  have hq₂_nonneg : 0 ≤ q₂ := by rw [hq₂_eq]; exact Real.sqrt_nonneg _
  have hq₂_lt : q₂ < 1 := by
    rw [hq₂_eq, Real.sqrt_lt' zero_lt_one]; norm_num; exact hq₁_lt
  let C_fac : ℝ := Real.exp (2 * (J : ℝ) * |φ.im|) * ((2 * J + 1 : ℕ) : ℝ) * A
  have hM : Summable (fun n : ℤ => C_fac * q₂ ^ n.natAbs) :=
    summable_geom_int (by positivity) hq₂_nonneg hq₂_lt
  have hbd : ∀ n : ℤ, ∀ z ∈ ball (θ : ℂ) r_θ,
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.coeff n j s c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ))‖ ≤
      C_fac * q₂ ^ n.natAbs := by
    intro n z hz
    have hz_im : |z.im| ≤ r_θ := by
      have h1 : |z.im| = |(z - (θ : ℂ)).im| := by simp
      rw [h1]
      exact (Complex.abs_im_le_norm (z - (θ : ℂ))).trans (by simpa [dist_eq_norm] using (mem_ball.mp hz).le)
    refine (norm_sum_le _ _).trans ?_
    have hcard : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2 * J + 1 := by rw [Int.card_Icc]; omega
    calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          ‖F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ))‖
        ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
            (A * q₁ ^ n.natAbs) * (Real.exp (2 * (J : ℝ) * |φ.im|) * (Real.exp (2 * r_θ)) ^ n.natAbs) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          have hcoef : ‖F.coeff n j s c‖ ≤ A * q₁ ^ n.natAbs :=
            ((F.maj_bound n j s hs c hc).trans (hd n j)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq_le _) hA)
          have hexp : ‖Complex.exp (2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ))‖ ≤
              Real.exp (2 * (J : ℝ) * |φ.im|) * (Real.exp (2 * r_θ)) ^ n.natAbs := by
            rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have him : (2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ)).re =
                -2 * (n : ℝ) * z.im - 2 * (j : ℝ) * φ.im := by
              simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
                Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
                Complex.re_ofNat, Complex.im_ofNat]
              ring
            rw [him]
            have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
              rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
            have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
              rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
            have h1 : -2 * (n : ℝ) * z.im ≤ (n.natAbs : ℝ) * (2 * r_θ) := by
              calc -2 * (n : ℝ) * z.im ≤ |-2 * (n : ℝ) * z.im| := le_abs_self _
                _ = 2 * |(n : ℝ)| * |z.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
                _ ≤ 2 * (n.natAbs : ℝ) * r_θ := by rw [hn_abs]; gcongr
                _ = (n.natAbs : ℝ) * (2 * r_θ) := by ring
            have h2 : -2 * (j : ℝ) * φ.im ≤ 2 * (J : ℝ) * |φ.im| := by
              calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
                _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
                _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
            linarith
          exact mul_le_mul hcoef hexp (norm_nonneg _) (by positivity)
      _ = C_fac * q₂ ^ n.natAbs := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          dsimp only [C_fac, q₂]
          rw [mul_pow]
          ring
  have hd_c := hasDerivAt_tsum_int (S := ball (θ : ℂ) r_θ) isOpen_ball hM
    (fun n => DifferentiableOn.fun_sum fun j _ =>
      (differentiableOn_const _).mul (Differentiable.differentiableOn <|
        Complex.differentiable_exp.comp ((differentiable_const _).mul
          (((differentiable_const _).mul differentiable_id).add (differentiable_const _)))))
    hbd (Metric.mem_ball_self hr_pos)
  have hd_r := hd_c.comp_ofReal
  refine hd_r.congr_deriv ?_
  unfold evalDTheta
  congr 1; ext n
  have hdt : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ)))
      (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        (2 * Complex.I * (n : ℂ)) * F.coeff n j s c *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) (θ : ℂ) := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hlin : HasDerivAt (fun z : ℂ => 2 * Complex.I * ((n : ℂ) * z + (j : ℂ) * φ))
        (2 * Complex.I * (n : ℂ)) (θ : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ => (n : ℂ) * z + (j : ℂ) * φ) (n : ℂ) (θ : ℂ) := by
        simpa using ((hasDerivAt_id (θ : ℂ)).const_mul (n : ℂ)).add_const ((j : ℂ) * φ)
      simpa [mul_assoc] using h1.const_mul (2 * Complex.I)
    convert (hlin.cexp.const_mul (F.coeff n j s c)) using 1
    ring
  exact hdt.deriv

/-- Exact homological equation identity:
`L (F.solveL N) = ∂_θ U + (2N + s) ∂_φ U = F - ⟨F⟩`! -/
lemma eval_solveL_homological (N : ℕ) (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (hrad : rad ≤ 1 / 168) (hJ : J ≤ 6) (F : WPoly s₀ c₀ rad J)
    (θ : ℝ) (φ : ℂ) {s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    let U := F.solveL N hs₀ hrad hJ
    U.evalDTheta (θ : ℂ) φ s c + (2 * (N : ℂ) + s) * U.dPhi.eval (θ : ℂ) φ s c =
      F.eval (θ : ℂ) φ s c - F.mean.eval (θ : ℂ) φ s c := by
  intro U
  -- Both series on the LHS are summable!
  have hsum1 : Summable (fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      (2 * Complex.I * (n : ℂ)) * U.coeff n j s c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) := by
    obtain ⟨A, q, hA, hq0, hq1, hd⟩ := U.geom_decay
    let q₁ : ℝ := (1 + q) / 2
    have hq₁_pos : 0 < q₁ := by dsimp only [q₁]; linarith
    have hq₁_lt : q₁ < 1 := by dsimp only [q₁]; linarith
    -- For all m : ℕ, (m : ℝ) * q^m ≤ C * q₁^m!
    have hpoly : ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, (m : ℝ) * q ^ m ≤ C * q₁ ^ m := by
      have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) * (q / q₁) ^ m) atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_lt_one (div_nonneg hq0 hq₁_pos.le) ((div_lt_one hq₁_pos).mpr (by dsimp only [q₁]; linarith))
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine ⟨max C 0, le_max_right _ _, fun m => ?_⟩
      have hm : (m : ℝ) * (q / q₁) ^ m ≤ max C 0 := (hC ⟨m, rfl⟩).trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hm (pow_nonneg hq₁_pos.le m)
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq₁_pos.ne'] at hmul
      exact hmul
    obtain ⟨C, hC, hCm⟩ := hpoly
    let K : ℝ := 2 * Real.exp (2 * (J : ℝ) * |φ.im|) * ((2 * J + 1 : ℕ) : ℝ) * A * C
    refine Summable.of_norm_bounded (summable_geom_int (by positivity : 0 ≤ K) hq₁_pos.le hq₁_lt) fun n => ?_
    refine (norm_sum_le _ _).trans ?_
    have hcard : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2 * J + 1 := by rw [Int.card_Icc]; omega
    calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          ‖(2 * Complex.I * (n : ℂ)) * U.coeff n j s c *
            Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖
        ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
            2 * Real.exp (2 * (J : ℝ) * |φ.im|) * A * (C * q₁ ^ n.natAbs) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_intCast]
          have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [hn_abs]
          have hU := (U.maj_bound n j s hs c hc).trans (hd n j)
          have hexp : ‖Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖ ≤
              Real.exp (2 * (J : ℝ) * |φ.im|) := by
            rw [Complex.norm_exp]
            have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
              simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
                Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
                Complex.re_ofNat, Complex.im_ofNat]
              ring
            rw [him]; apply Real.exp_le_exp.mpr
            have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
              rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
            calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
              _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
              _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
          calc 2 * (n.natAbs : ℝ) * ‖U.coeff n j s c‖ *
                ‖Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))‖
              ≤ 2 * (n.natAbs : ℝ) * (A * q ^ n.natAbs) * Real.exp (2 * (J : ℝ) * |φ.im|) := by gcongr
            _ = 2 * Real.exp (2 * (J : ℝ) * |φ.im|) * A * ((n.natAbs : ℝ) * q ^ n.natAbs) := by ring
            _ ≤ 2 * Real.exp (2 * (J : ℝ) * |φ.im|) * A * (C * q₁ ^ n.natAbs) :=
              mul_le_mul_of_nonneg_left (hCm n.natAbs) (by positivity)
      _ = K * q₁ ^ n.natAbs := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; dsimp only [K]; ring
  have hsum2 : Summable (fun n : ℤ => (2 * (N : ℂ) + s) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      U.dPhi.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) := by
    refine Summable.mul_left _ ?_
    refine Summable.of_norm_bounded (U.dPhi.summable_maj_sum.mul_left (Real.exp (2 * (J : ℝ) * |φ.im|))) fun n => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (U.dPhi.maj_bound n j s hs c hc) ?_ (norm_nonneg _) (U.dPhi.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]; apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
  have hsumF : Summable (fun n : ℤ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) := by
    refine Summable.of_norm_bounded (F.summable_maj_sum.mul_left (Real.exp (2 * (J : ℝ) * |φ.im|))) fun n => ?_
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (F.maj_bound n j s hs c hc) ?_ (norm_nonneg _) (F.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)).re = -2 * (j : ℝ) * φ.im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]; apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * φ.im ≤ |-2 * (j : ℝ) * φ.im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |φ.im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * |φ.im| := by gcongr
  have hsumM : Summable (fun n : ℤ => if n = 0 then F.coeff 0 0 s c else 0) :=
    summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp [Finset.mem_singleton.not.mp hn])
  rw [eval_mean, show F.coeff 0 0 s c = ∑' n : ℤ, if n = 0 then F.coeff 0 0 s c else 0 from by
    rw [tsum_eq_single (0 : ℤ)] <;> simp]
  unfold evalDTheta eval
  rw [← tsum_mul_left, ← hsum1.tsum_add hsum2, ← hsumF.tsum_sub hsumM]
  congr 1; ext n
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hrhs_split : (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) -
      (if n = 0 then F.coeff 0 0 s c else 0) =
      ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        (if n = 0 ∧ j = 0 then (0 : ℂ) else F.coeff n j s c) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)) := by
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(J : ℤ)) (J : ℤ) := by rw [Finset.mem_Icc]; omega
    by_cases hn : n = 0
    · subst hn
      simp only [↓reduceIte, true_and, Int.cast_zero]
      have hsplit := Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) (J : ℤ))
        (fun j => F.coeff 0 j s c * Complex.exp (2 * Complex.I * ((0 : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) h0mem
      have hsplit2 := Finset.add_sum_erase (Finset.Icc (-(J : ℤ)) (J : ℤ))
        (fun j => (if j = 0 then (0 : ℂ) else F.coeff 0 j s c) *
          Complex.exp (2 * Complex.I * ((0 : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) h0mem
      rw [← hsplit, ← hsplit2]
      simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one, ↓reduceIte,
        zero_add, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      simp [hj0]
    · simp only [hn, ↓reduceIte, sub_zero, false_and]
  rw [hrhs_split]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h0 : n = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp [U, solveL, dPhi]
  · simp only [h0, ↓reduceIte, U, solveL, dPhi]
    have hj_le : j.natAbs ≤ J := by rw [Finset.mem_Icc] at hj; omega
    have hden_ne : 2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)) ≠ 0 := by
      have hdiv_pos : (1 / 28 : ℝ) ≤ ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := by
        by_cases hj0 : j = 0
        · subst hj0
          have hn0 : n ≠ 0 := fun hn => h0 ⟨hn, rfl⟩
          exact le_trans (by norm_num : (1 / 28 : ℝ) ≤ 1) (by simpa using smallDivisor_j_zero hn0 N s)
        · exact smallDivisor_lower_bound hs₀ N hj0 (le_trans hj_le hJ) (ball_subset_ball hrad hs)
      intro hzero
      have hnorm0 : ‖2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s))‖ = 0 := by rw [hzero, norm_zero]
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one] at hnorm0
      linarith
    have hcomb : 2 * Complex.I * (n : ℂ) * (F.coeff n j s c / (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)))) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)) +
        (2 * (N : ℂ) + s) * (2 * Complex.I * (j : ℂ) * (F.coeff n j s c / (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)))) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ))) =
        (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s))) *
          (F.coeff n j s c / (2 * Complex.I * ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)))) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * φ)) := by ring
    rw [hcomb, mul_div_cancel₀ _ hden_ne]

/-- Construct a constant-in-angles (`J = 0`) `WPoly` from a holomorphic function `f(s, c)`. -/
noncomputable def ofHolo0 (s₀ c₀ rad : ℝ) (f : ℂ → ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hs : ∀ c ∈ ball (c₀ : ℂ) rad, DifferentiableOn ℂ (fun s => f s c) (ball (s₀ : ℂ) rad))
    (hc : ∀ s ∈ ball (s₀ : ℂ) rad, DifferentiableOn ℂ (fun c => f s c) (ball (c₀ : ℂ) rad))
    (hreal : ∀ (s c : ℝ), (s : ℂ) ∈ ball (s₀ : ℂ) rad → (c : ℂ) ∈ ball (c₀ : ℂ) rad →
      f (s : ℂ) (c : ℂ) = starRingEnd ℂ (f (s : ℂ) (c : ℂ)))
    (hbd : ∀ s ∈ ball (s₀ : ℂ) rad, ∀ c ∈ ball (c₀ : ℂ) rad, ‖f s c‖ ≤ M) :
    WPoly s₀ c₀ rad 0 where
  coeff := fun n j s c => if n = 0 ∧ j = 0 then f s c else 0
  supp := fun n j s c hj => by
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  holo_s := fun n j c hc' => by split_ifs; exact hs c hc'; exact differentiableOn_const 0
  holo_c := fun n j s hs' => by split_ifs; exact hc s hs'; exact differentiableOn_const 0
  real_symm := fun n j s c hs' hc' => by
    by_cases h : n = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩; simpa using hreal s c hs' hc'
    · simp [h]
  maj := fun n j => if n = 0 ∧ j = 0 then M else 0
  maj_nonneg := fun n j => by split_ifs; exact hM; exact le_rfl
  maj_supp := fun n j hj => by
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  maj_bound := fun n j s hs' c hc' => by split_ifs; exact hbd s hs' c hc'; simp
  geom_decay := ⟨M, 0, hM, le_rfl, zero_lt_one, fun n j => by
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; simp
    · exact mul_nonneg hM (pow_nonneg le_rfl _)⟩

lemma wnorm_ofHolo0_le (s₀ c₀ rad : ℝ) (f : ℂ → ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hs hc hreal hbd) :
    (WPoly.ofHolo0 s₀ c₀ rad f M hM hs hc hreal hbd).wnorm ≤ M := by
  unfold wnorm ofHolo0
  dsimp only
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [hn]

lemma eval_ofHolo0 (s₀ c₀ rad : ℝ) (f : ℂ → ℂ → ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hs hc hreal hbd) (θ φ s c : ℂ) :
    (WPoly.ofHolo0 s₀ c₀ rad f M hM hs hc hreal hbd).eval θ φ s c = f s c := by
  unfold eval ofHolo0
  dsimp only
  rw [tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; simp [hn]

end WPoly

end AttractingTori.Proofs.AveragingReturn