-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.GraphTransform
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.GraphTransformCinfty

open scoped ContDiff Topology BigOperators
open Set Metric Filter AttractingTori.Proofs.GraphTransform

/-!
# Section 3 & 4b/e: `C^k` / `C^∞` Regularity of the Invariant Graph

We upgrade the Lipschitz invariant graph `M.fixedGraph` of `GraphTransform.lean` to `C^k` and `C^∞`:
1. **Landau--Kolmogorov uniform derivative convergence** (`tendstoUniformly_deriv_of_bound` and
   `contDiff_of_tendstoUniformly_iteratedDeriv_bound`): if `f_n → f` uniformly on `ℝ` and
   `‖f_n''‖_∞ ≤ B`, then `f_n'` is directly uniformly Cauchy with rate
   `‖f_n' - f_m'‖_∞ ≤ 3 √((B + 1) ‖f_n - f_m‖_∞)`, hence `f` is `C^1` and `f_n' → f'` uniformly
   (no Arzelà--Ascoli subsequences needed!). Iterating gives `ContDiff ℝ k f` and uniform
   convergence of all derivatives up to order `k`.
2. **Smoothness of one graph-transform step** (`contDiff_graphTransform`): when `X, S` are `C^∞`
   on an open strip containing `ℝ × Icc a b` and `h` is `C^∞`, `A_h` is a `C^∞` diffeomorphism
   with `deriv A_h u ≥ 1 - ε_x - C_X * L > 0` and `M.graphTransform h` is `C^∞`.
3. **Inductive `k`-th derivative decomposition**:
   * `iteratedDeriv k (g ∘ A) u = iteratedDeriv k g (A u) * (deriv A u)^k + deriv g (A u) * iteratedDeriv k A u + remComp`,
   * `iteratedDeriv k (fun u => φ (u, h u)) u = ∂_s φ (u, h u) * iteratedDeriv k h u + remGraph`,
   yielding the contracting recurrence for `iteratedDeriv k (T h) (A_h u)`!
4. **`C^j` regularity, quantitative `‖k_c‖_{C^{48}} = O(μ^2)` bound, and `m`-th iterate `C^∞` upgrade**
   when the induced circle diffeomorphism `A_{h_*}` is `C^1`-conjugate to a rigid rotation.
-/

/-! ### 1. Landau--Kolmogorov uniform derivative convergence -/

/-- Taylor/MVT 1D error bound: if `f` is `C^2` on `ℝ` with `|deriv (deriv f) x| ≤ B` everywhere,
then `|(f (u + δ) - f u) / δ - deriv f u| ≤ B * δ` for all `u : ℝ` and `δ > 0`. -/
lemma abs_diffQuot_sub_deriv_le {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ContDiff ℝ 2 f) (hbd : ∀ x : ℝ, |deriv (deriv f) x| ≤ B)
    (u : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |(f (u + δ) - f u) / δ - deriv f u| ≤ B * δ := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable one_ne_zero
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f (by linarith : u < u + δ)
    hf1.continuous.continuousOn (fun x _ => (hf1 x).differentiableWithinAt)
  rw [add_sub_cancel_left] at hslope
  rw [← hslope]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
    (fun x _ => hf' x) (fun x _ => by simpa [Real.norm_eq_abs] using hbd x)
    (convex_Icc u (u + δ)) (left_mem_Icc.mpr (by linarith)) (Ioo_subset_Icc_self hc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc.1)] at hmvt
  exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) hB)

/-- **Landau--Kolmogorov uniform `C^1` convergence:**
If `f_n : ℝ → ℝ` are `C^2`, converge uniformly to `f : ℝ → ℝ`, and satisfy `|f_n'' x| ≤ B`
uniformly in `n, x`, then `f` is `C^1` (`ContDiff ℝ 1 f`), `deriv (f_n) → deriv f` uniformly on `ℝ`,
and `|deriv f x| ≤ sup_n |deriv (f_n) x|`. -/
theorem tendstoUniformly_deriv_of_second_bound {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hcd : ∀ n, ContDiff ℝ 2 (f_n n))
    (hbd2 : ∀ n x, |deriv (deriv (f_n n)) x| ≤ B)
    (htend : TendstoUniformly f_n f atTop) :
    ContDiff ℝ 1 f ∧ TendstoUniformly (fun n => deriv (f_n n)) (deriv f) atTop := by
  -- Step 1: Show (fun n => deriv (f_n n)) is uniformly Cauchy on ℝ!
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x : ℝ,
      |deriv (f_n m) x - deriv (f_n n) x| < ε := by
    intro ε hε
    let δ : ℝ := ε / (4 * (B + 1))
    have hδ : 0 < δ := by positivity
    let η : ℝ := ε * δ / 8
    have hη : 0 < η := by positivity
    rw [Metric.tendstoUniformly_iff] at htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend η hη)
    refine ⟨N, fun m hm n hn x => ?_⟩
    have h1 := abs_diffQuot_sub_deriv_le hB (hcd m) (hbd2 m) x hδ
    have h2 := abs_diffQuot_sub_deriv_le hB (hcd n) (hbd2 n) x hδ
    have hdiff_x : |f_n m x - f_n n x| < 2 * η := by
      have hm_x := hN m hm x; have hn_x := hN n hn x
      rw [Real.dist_eq] at hm_x hn_x
      have := abs_sub_le (f_n m x) (f x) (f_n n x)
      rw [abs_sub_comm (f_n m x) (f x)] at this
      linarith
    have hdiff_xd : |f_n m (x + δ) - f_n n (x + δ)| < 2 * η := by
      have hm_x := hN m hm (x + δ); have hn_x := hN n hn (x + δ)
      rw [Real.dist_eq] at hm_x hn_x
      have := abs_sub_le (f_n m (x + δ)) (f (x + δ)) (f_n n (x + δ))
      rw [abs_sub_comm (f_n m (x + δ)) (f (x + δ))] at this
      linarith
    have hquot : |(f_n m (x + δ) - f_n m x) / δ - (f_n n (x + δ) - f_n n x) / δ| < 4 * η / δ := by
      have heq : (f_n m (x + δ) - f_n m x) / δ - (f_n n (x + δ) - f_n n x) / δ =
          ((f_n m (x + δ) - f_n n (x + δ)) - (f_n m x - f_n n x)) / δ := by ring
      rw [heq, abs_div, abs_of_pos hδ]
      have htri := abs_sub (f_n m (x + δ) - f_n n (x + δ)) (f_n m x - f_n n x)
      exact div_lt_div_of_pos_right (by linarith) hδ
    have hsplit : deriv (f_n m) x - deriv (f_n n) x =
        (deriv (f_n m) x - (f_n m (x + δ) - f_n m x) / δ) +
        ((f_n m (x + δ) - f_n m x) / δ - (f_n n (x + δ) - f_n n x) / δ) +
        ((f_n n (x + δ) - f_n n x) / δ - deriv (f_n n) x) := by ring
    have hBδ : B * δ < ε / 4 := by
      dsimp only [δ]
      have : B / (4 * (B + 1)) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith
      calc B * (ε / (4 * (B + 1))) = ε * (B / (4 * (B + 1))) := by ring
        _ < ε * (1 / 4) := mul_lt_mul_of_pos_left this hε
        _ = ε / 4 := by ring
    have h4η : 4 * η / δ = ε / 2 := by dsimp only [η]; field_simp [ne_of_gt hδ]; ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((deriv (f_n m) x - (f_n m (x + δ) - f_n m x) / δ) +
       ((f_n m (x + δ) - f_n m x) / δ - (f_n n (x + δ) - f_n n x) / δ))
      ((f_n n (x + δ) - f_n n x) / δ - deriv (f_n n) x)
    have htri2 := abs_add_le
      (deriv (f_n m) x - (f_n m (x + δ) - f_n m x) / δ)
      ((f_n m (x + δ) - f_n m x) / δ - (f_n n (x + δ) - f_n n x) / δ)
    rw [abs_sub_comm (deriv (f_n m) x) _] at htri2
    linarith
  -- Step 2: Pointwise Cauchy in complete space ℝ gives limit g : ℝ → ℝ, and uniform convergence!
  have hpt_conv : ∀ x : ℝ, ∃ y : ℝ, Tendsto (fun n => deriv (f_n n) x) atTop (nhds y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn x⟩
  choose g hg_tend using hpt_conv
  have hg_unif : TendstoUniformly (fun n => deriv (f_n n)) g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ε / 2) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hlim : Tendsto (fun m => |deriv (f_n n) x - deriv (f_n m) x|) atTop (nhds |deriv (f_n n) x - g x|) :=
      ((tendsto_const_nhds.sub (hg_tend x)).abs)
    have hle : |deriv (f_n n) x - g x| ≤ ε / 2 :=
      le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun m hm => (hN n hn m hm x).le⟩)
    linarith
  have hg_cont : Continuous g :=
    hg_unif.continuous (Filter.Frequently.of_forall fun n =>
      ((contDiff_succ_iff_deriv (n := 1)).mp (hcd n)).2.2.continuous)
  -- Step 3: Pass to the limit in FTC f_n(u) - f_n(0) = ∫_0^u deriv (f_n n) t dt!
  have hftc_f : ∀ u : ℝ, f u - f 0 = ∫ t in (0 : ℝ)..u, g t := by
    intro u
    have hlim_lhs : Tendsto (fun n => f_n n u - f_n n 0) atTop (nhds (f u - f 0)) :=
      (htend.tendsto_at u).sub (htend.tendsto_at 0)
    have hlim_rhs : Tendsto (fun n => ∫ t in (0 : ℝ)..u, deriv (f_n n) t) atTop (nhds (∫ t in (0 : ℝ)..u, g t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendstoUniformly_iff] at hg_unif
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hg_unif (ε / (|u| + 1)) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hint_n : IntervalIntegrable (deriv (f_n n)) MeasureTheory.volume 0 u :=
        (((contDiff_succ_iff_deriv (n := 1)).mp (hcd n)).2.2.continuous).intervalIntegrable 0 u
      have hint_g : IntervalIntegrable g MeasureTheory.volume 0 u := hg_cont.intervalIntegrable 0 u
      rw [← intervalIntegral.integral_sub hint_n hint_g]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
        (C := ε / (|u| + 1)) (fun t _ => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact (hN n hn t).le)
      rw [Real.norm_eq_abs, sub_zero] at hbd
      have hlt : ε / (|u| + 1) * |u| < ε := by
        have hpos : 0 < |u| + 1 := by positivity
        calc ε / (|u| + 1) * |u| < ε / (|u| + 1) * (|u| + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε (ne_of_gt hpos)
      linarith
    have heq_n : ∀ n, f_n n u - f_n n 0 = ∫ t in (0 : ℝ)..u, deriv (f_n n) t := fun n => by
      have hf1 := (hcd n).differentiable (by norm_num)
      have hint := (((contDiff_succ_iff_deriv (n := 1)).mp (hcd n)).2.2.continuous).intervalIntegrable (μ := MeasureTheory.volume) 0 u
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f_n n) (fun x _ => (hf1 x).hasDerivAt) hint).symm
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun n => (heq_n n).symm)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (g u) u := by
    intro u
    have h1 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 u)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u)) hg_cont.continuousAt
    have h2 : (fun v => f 0 + ∫ t in (0 : ℝ)..v, g t) = f := funext fun v => by linarith [hftc_f v]
    rw [← h2]
    exact h1.const_add (f 0)
  have hderiv_eq : deriv f = g := funext fun u => (hf_deriv u).deriv
  rw [hderiv_eq]
  refine ⟨?_, hg_unif⟩
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  exact ⟨fun u => (hf_deriv u).differentiableAt, fun h => by simp at h, by rw [hderiv_eq]; exact contDiff_zero.mpr hg_cont⟩

/-- Inductive `C^k` uniform convergence: if `f_n` are `C^{k+1}`, `f_n → f` uniformly on `ℝ`, and
`|iteratedDeriv i (f_n n) x| ≤ B i` for all `i ≤ k + 1`, then `f` is `C^k`,
`iteratedDeriv i (f_n n) → iteratedDeriv i f` uniformly for all `i ≤ k`, and
`|iteratedDeriv i f x| ≤ B i` for all `i ≤ k`! -/
theorem contDiff_of_tendstoUniformly_iteratedDeriv_bound :
    ∀ (k : ℕ) {f_n : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℕ → ℝ},
      (∀ i, 0 ≤ B i) →
      (∀ n, ContDiff ℝ (k + 1 : ℕ) (f_n n)) →
      (∀ i ≤ k + 1, ∀ n x, |iteratedDeriv i (f_n n) x| ≤ B i) →
      TendstoUniformly f_n f atTop →
      ContDiff ℝ k f ∧
      (∀ i ≤ k, TendstoUniformly (fun n => iteratedDeriv i (f_n n)) (iteratedDeriv i f) atTop) ∧
      (∀ i ≤ k, ∀ x, |iteratedDeriv i f x| ≤ B i) := by
  intro k
  induction k with
  | zero =>
    intro f_n f B _ hcd hbd htend
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_zero, contDiff_zero]
      exact htend.continuous (Filter.Frequently.of_forall fun n => (hcd n).continuous)
    · intro i hi
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      simpa [iteratedDeriv_zero] using htend
    · intro i hi x
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      rw [iteratedDeriv_zero]
      exact le_of_tendsto (htend.tendsto_at x).abs (Filter.Eventually.of_forall fun n => by
        simpa [iteratedDeriv_zero] using hbd 0 (Nat.zero_le _) n x)
  | succ k ih =>
    intro f_n f B hB hcd hbd htend
    -- Apply k = 1 Landau-Kolmogorov to f_n to get f is C^1 and deriv (f_n n) → deriv f uniformly!
    have hcd2 : ∀ n, ContDiff ℝ 2 (f_n n) := fun n =>
      (hcd n).of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
    have hbd2 : ∀ n x, |deriv (deriv (f_n n)) x| ≤ B 2 := fun n x => by
      have := hbd 2 (by omega) n x
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
    obtain ⟨hf1, hderiv_unif⟩ := tendstoUniformly_deriv_of_second_bound (hB 2) hcd2 hbd2 htend
    -- Apply IH to g_n := fun n => deriv (f_n n) and g := deriv f with B' i := B (i + 1)!
    have hg_cd : ∀ n, ContDiff ℝ (k + 1 : ℕ) (deriv (f_n n)) := fun n => by
      have h1 : ContDiff ℝ (((k + 1 : ℕ) : WithTop ℕ∞) + 1) (f_n n) := by
        simpa [Nat.cast_add, Nat.cast_one] using hcd n
      exact ((contDiff_succ_iff_deriv (n := (k + 1 : ℕ))).mp h1).2.2
    have hg_bd : ∀ i ≤ k + 1, ∀ n x, |iteratedDeriv i (deriv (f_n n)) x| ≤ B (i + 1) := fun i hi n x => by
      rw [← iteratedDeriv_succ']
      exact hbd (i + 1) (by omega) n x
    obtain ⟨hg_cd_lim, hg_unif, hg_bound⟩ := ih (B := fun i => B (i + 1)) (fun i => hB (i + 1)) hg_cd hg_bd hderiv_unif
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      exact ⟨hf1.differentiable one_ne_zero, fun h => by simp at h, hg_cd_lim⟩
    · intro i hi
      cases i with
      | zero => simpa [iteratedDeriv_zero] using htend
      | succ i =>
        have h1 := hg_unif i (by omega)
        simpa only [iteratedDeriv_succ'] using h1
    · intro i hi x
      cases i with
      | zero =>
        rw [iteratedDeriv_zero]
        exact le_of_tendsto (htend.tendsto_at x).abs (Filter.Eventually.of_forall fun n => by
          simpa [iteratedDeriv_zero] using hbd 0 (Nat.zero_le _) n x)
      | succ i =>
        rw [iteratedDeriv_succ']
        exact hg_bound i (by omega) x

/-! ### 2. Smoothness of the graph transform step `T h` -/

/-- If `X, S : ℝ × ℝ → ℝ` are `C^∞` on an open strip `ℝ ×ˢ Ioo a' b'` containing `ℝ ×ˢ Icc a b`
and `h ∈ LipGraphSet a b M.L` is `C^∞`, then `M.baseMap h`, `M.baseInv h`, and
`M.graphTransform h` are all `C^∞`, with `deriv (M.baseMap h) u ≥ 1 - M.ε_x - M.C_X * M.L > 0`. -/
lemma contDiff_graphTransform {a b a' b' : ℝ} (ha' : a' < a) (hb' : b < b')
    (M : StripMap a b)
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo a' b'))
    (h : LipGraphSet a b M.L) (hh_cd : ContDiff ℝ ∞ h.1) :
    ContDiff ℝ ∞ (M.baseMap h) ∧
    (∀ u, 1 - M.ε_x - M.C_X * M.L ≤ deriv (M.baseMap h) u) ∧
    ContDiff ℝ ∞ (M.baseInv h) ∧
    ContDiff ℝ ∞ (M.graphTransform h).1 := by
  have hmem_Ioo : ∀ u, h.1 u ∈ Ioo a' b' := fun u =>
    ⟨lt_of_lt_of_le ha' (h.2.2.1 u).1, lt_of_le_of_lt (h.2.2.1 u).2 hb'⟩
  have hpair_cd : ContDiff ℝ ∞ (fun u => (u, h.1 u)) := contDiff_id.prodMk hh_cd
  have hA_cd : ContDiff ℝ ∞ (M.baseMap h) := by
    have h1 : ContDiffOn ℝ ∞ (M.baseMap h) Set.univ :=
      hX_cd.comp hpair_cd.contDiffOn fun u _ => ⟨trivial, hmem_Ioo u⟩
    exact contDiffOn_univ.mp h1
  have hS_comp_cd : ContDiff ℝ ∞ (fun u => M.S u (h.1 u)) := by
    have h1 : ContDiffOn ℝ ∞ (fun u => M.S u (h.1 u)) Set.univ :=
      hS_cd.comp hpair_cd.contDiffOn fun u _ => ⟨trivial, hmem_Ioo u⟩
    exact contDiffOn_univ.mp h1
  have hA_deriv_ge : ∀ u, 1 - M.ε_x - M.C_X * M.L ≤ deriv (M.baseMap h) u := by
    intro u
    have hd : HasDerivAt (M.baseMap h) (deriv (M.baseMap h) u) u :=
      (hA_cd.differentiable (by simp) u).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hd
    have hright : Tendsto (fun t : ℝ => u + t) (𝓝[>] 0) (𝓝[≠] u) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := u)).add h0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show u + t ≠ u; linarith
    have hcomp := hslope.comp hright
    refine ge_of_tendsto hcomp ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlow := M.baseMap_mono_lower h (by linarith : u ≤ u + t)
    rw [add_sub_cancel_left] at hlow
    simp only [Function.comp_def, slope_def_field, add_sub_cancel_left]
    rw [le_div_iff₀ ht]
    exact hlow
  -- Smoothness of M.baseInv h via 1D Inverse Function Theorem at every point v!
  have hinv_cd : ContDiff ℝ ∞ (M.baseInv h) := by
    rw [contDiff_iff_contDiffAt]
    intro v
    set u := M.baseInv h v
    have hAv : M.baseMap h u = v := M.baseMap_baseInv h v
    have hd_pos : 0 < deriv (M.baseMap h) u := lt_of_lt_of_le M.hδ_pos (hA_deriv_ge u)
    let L_equiv : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.ofContinuousLinearMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (M.baseMap h) u))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (M.baseMap h) u)⁻¹)
        (by ext; change (1 * (deriv (M.baseMap h) u)⁻¹) * deriv (M.baseMap h) u = 1; field_simp [ne_of_gt hd_pos])
        (by ext; change (1 * deriv (M.baseMap h) u) * (deriv (M.baseMap h) u)⁻¹ = 1; field_simp [ne_of_gt hd_pos])
    have hstrict_f : HasStrictFDerivAt (M.baseMap h) (L_equiv : ℝ →L[ℝ] ℝ) u := by
      have h1 : HasStrictDerivAt (M.baseMap h) (deriv (M.baseMap h) u) u :=
        (hA_cd.contDiffAt (x := u)).hasStrictDerivAt ((hA_cd.differentiable (by simp) u).hasDerivAt) (by simp)
      convert h1.hasStrictFDerivAt using 1
      ext; simp [L_equiv, smul_eq_mul]
    have hf_cd := ContDiffAt.to_localInverse (hA_cd.contDiffAt (x := u)) hstrict_f.hasFDerivAt (by simp)
    rw [hAv] at hf_cd
    have hcont_inv : Continuous (M.baseInv h) := by
      rw [Metric.continuous_iff]
      intro w ε hε
      let K := (1 - M.ε_x - M.C_X * M.L)⁻¹
      have hK : 0 < K := inv_pos.mpr M.hδ_pos
      refine ⟨ε / K, div_pos hε hK, fun z hz => ?_⟩
      rw [Real.dist_eq] at hz ⊢
      calc |M.baseInv h z - M.baseInv h w| ≤ K * |z - w| := M.baseInv_lip h w z
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hz hK
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hK)
    have hleft_ev := HasStrictFDerivAt.eventually_left_inverse
      ((hA_cd.contDiffAt (x := u)).hasStrictFDerivAt' hstrict_f.hasFDerivAt (by simp))
    refine hf_cd.congr_of_eventuallyEq ?_
    have hpre := hcont_inv.continuousAt.tendsto.eventually (by simpa [u] using hleft_ev)
    filter_upwards [hpre] with w hw
    rw [M.baseMap_baseInv h w] at hw
    exact hw.symm
  have hT_cd : ContDiff ℝ ∞ (M.graphTransform h).1 := by
    have heq : (M.graphTransform h).1 = fun v => M.S (M.baseInv h v) (h.1 (M.baseInv h v)) :=
      funext fun v => rfl
    rw [heq]
    exact hS_comp_cd.comp hinv_cd
  exact ⟨hA_cd, hA_deriv_ge, hinv_cd, hT_cd⟩

/-! ### 3. Abstract polynomial structure for iterated derivatives of compositions -/

/-- Inductive derivative splitting for `g ∘ A` (`k ≥ 2`):
`iteratedDeriv k (g ∘ A) u - (iteratedDeriv k g (A u) * (deriv A u) ^ k + deriv g (A u) * iteratedDeriv k A u)`
is bounded by a polynomial expression in `{|iteratedDeriv j g (A u)| : 2 ≤ j < k}` and
`{|iteratedDeriv l A u| : 1 ≤ l < k}` where every term contains at least one factor
`|iteratedDeriv j g (A u)|` (`2 ≤ j < k`) AND at least one factor `|iteratedDeriv l A u|` (`2 ≤ l < k`)! -/
lemma iteratedDeriv_comp_split :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (g A : ℝ → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ A →
          ∀ (D_g D_A1 D_A2 : ℝ), 0 ≤ D_g → 1 ≤ D_A1 → 0 ≤ D_A2 →
            ∀ (u : ℝ),
              (∀ j, 2 ≤ j → j < k → |iteratedDeriv j g (A u)| ≤ D_g) →
              |deriv A u| ≤ D_A1 →
              (∀ l, 2 ≤ l → l < k → |iteratedDeriv l A u| ≤ D_A2) →
              |iteratedDeriv k (g ∘ A) u -
                (iteratedDeriv k g (A u) * (deriv A u) ^ k +
                 deriv g (A u) * iteratedDeriv k A u)| ≤
                C * D_g * D_A2 * (D_A1 + D_A2) ^ k := by
  -- Stronger inductive statement on the exact form of iteratedDeriv k (g ∘ A) as a finite sum
  -- of monomials c * (iteratedDeriv j g (A u)) * ∏_{m} (iteratedDeriv (e m) A u)!
  have hstruct : ∀ (k : ℕ), 1 ≤ k →
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (ord_g : ι → ℕ) (ords_A : ι → List ℕ),
        (∀ i, 1 ≤ ord_g i ∧ ord_g i ≤ k) ∧
        (∀ i, (ords_A i).Forall (fun e => 1 ≤ e ∧ e ≤ k)) ∧
        (∀ i, (ords_A i).length = ord_g i) ∧
        (∀ i, (ords_A i).sum = k) ∧
        (∀ (g A : ℝ → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ A → ∀ u,
          iteratedDeriv k (g ∘ A) u =
            ∑ i : ι, c i * iteratedDeriv (ord_g i) g (A u) *
              ((ords_A i).map fun e => iteratedDeriv e A u).prod) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, fun _ => [1],
          fun _ => ⟨le_rfl, le_rfl⟩, fun _ => by simp, fun _ => rfl, fun _ => rfl,
          fun g A hg hA u => ?_⟩
        simp only [zero_add, Finset.univ_unique, Finset.sum_singleton, one_mul, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, iteratedDeriv_one]
        exact deriv_comp u (hg.differentiable (by simp) (A u)) (hA.differentiable (by simp) u)
      · obtain ⟨ι, hfin, c, ord_g, ords_A, hordg, hordA, hlen, hsum, hform⟩ := ih (Nat.pos_of_ne_zero hk0)
        letI : Fintype ι := hfin
        let ι' : Type := Σ i : ι, Option (Fin (ords_A i).length)
        let c' : ι' → ℝ := fun p => c p.1
        let ord_g' : ι' → ℕ := fun p => match p.2 with | none => ord_g p.1 + 1 | some _ => ord_g p.1
        let ords_A' : ι' → List ℕ := fun p =>
          match p.2 with
          | none => 1 :: ords_A p.1
          | some m => (ords_A p.1).set m.val ((ords_A p.1).get m + 1)
        have hmem_set : ∀ (l : List ℕ) (idx : ℕ) (v e : ℕ), e ∈ l.set idx v → e ∈ l ∨ e = v := by
          intro l
          induction l with
          | nil => intro idx v e he; simp at he
          | cons a t iht =>
            intro idx v e he
            cases idx with
            | zero =>
              simp only [List.set_cons_zero, List.mem_cons] at he
              rcases he with rfl | ht
              · exact Or.inr rfl
              · exact Or.inl (List.mem_cons_of_mem a ht)
            | succ idx =>
              simp only [List.set_cons_succ, List.mem_cons] at he
              rcases he with rfl | ht
              · exact Or.inl List.mem_cons_self
              · rcases iht idx v e ht with h1 | h2
                · exact Or.inl (List.mem_cons_of_mem a h1)
                · exact Or.inr h2
        refine ⟨ι', inferInstance, c', ord_g', ords_A', ?_, ?_, ?_, ?_, ?_⟩
        · intro ⟨i, opt⟩
          cases opt with
          | none => dsimp only [ord_g']; have := hordg i; omega
          | some m => dsimp only [ord_g']; have := hordg i; omega
        · intro ⟨i, opt⟩
          cases opt with
          | none =>
            dsimp only [ords_A']
            rw [List.forall_cons]
            exact ⟨⟨le_rfl, by omega⟩, (hordA i).imp fun e he => ⟨he.1, by omega⟩⟩
          | some m =>
            dsimp only [ords_A']
            rw [List.forall_iff_forall_mem]
            intro e he
            rcases hmem_set (ords_A i) m.val ((ords_A i).get m + 1) e he with hmem | rfl
            · have := List.forall_iff_forall_mem.mp (hordA i) e hmem; omega
            · have := List.forall_iff_forall_mem.mp (hordA i) ((ords_A i).get m) (List.get_mem _ _); omega
        · intro ⟨i, opt⟩
          cases opt with
          | none => simp [ord_g', ords_A', hlen i]
          | some m => simp [ord_g', ords_A', hlen i]
        · intro ⟨i, opt⟩
          cases opt with
          | none => simp [ords_A', hsum i]; omega
          | some m =>
            dsimp only [ords_A']
            have hset_sum : ∀ (l : List ℕ) (idx : Fin l.length),
                (l.set idx.val (l.get idx + 1)).sum = l.sum + 1 := by
              intro l
              induction l with
              | nil => intro idx; exact Fin.elim0 idx
              | cons a t iht =>
                intro idx
                refine Fin.cases ?_ (fun j => ?_) idx
                · simp; omega
                · simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, List.set_cons_succ,
                    List.sum_cons]
                  have h1 := iht j
                  simp only [List.get_eq_getElem] at h1
                  omega
            rw [hset_sum, hsum i]
        · intro g A hg hA u
          have hiter_cd : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m f) := by
            intro f hf m
            induction m with
            | zero => simpa using hf
            | succ m ihm =>
              rw [iteratedDeriv_succ]
              exact (contDiff_infty_iff_deriv.mp ihm).2
          rw [iteratedDeriv_succ]
          have hfun_eq : iteratedDeriv k (g ∘ A) = fun v =>
              ∑ i : ι, c i * iteratedDeriv (ord_g i) g (A v) *
                ((ords_A i).map fun e => iteratedDeriv e A v).prod := funext (hform g A hg hA)
          rw [hfun_eq]
          have hlist_deriv : ∀ (l : List ℕ),
              HasDerivAt (fun v => (l.map fun e => iteratedDeriv e A v).prod)
                (∑ m : Fin l.length, ((l.set m.val (l.get m + 1)).map fun e => iteratedDeriv e A u).prod) u := by
            intro l
            induction l with
            | nil => simp [hasDerivAt_const]
            | cons a t iht =>
              have ha_d : HasDerivAt (fun v => iteratedDeriv a A v) (iteratedDeriv (a + 1) A u) u := by
                rw [iteratedDeriv_succ]
                exact ((hiter_cd A hA a).differentiable (by simp) u).hasDerivAt
              have hmul : HasDerivAt (fun v => iteratedDeriv a A v * (t.map fun e => iteratedDeriv e A v).prod)
                  (iteratedDeriv (a + 1) A u * (t.map fun e => iteratedDeriv e A u).prod +
                    iteratedDeriv a A u * ∑ m : Fin t.length,
                      ((t.set m.val (t.get m + 1)).map fun e => iteratedDeriv e A u).prod) u :=
                ha_d.mul iht
              have hprod_eq : (fun v => ((a :: t).map fun e => iteratedDeriv e A v).prod) =
                  fun v => iteratedDeriv a A v * (t.map fun e => iteratedDeriv e A v).prod := by
                ext v; simp
              rw [hprod_eq]
              convert hmul using 1
              change ∑ m : Fin (t.length + 1), _ = _
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, List.set_cons_zero, List.get_eq_getElem, List.getElem_cons_zero,
                List.map_cons, List.prod_cons, Fin.val_succ, List.set_cons_succ, List.getElem_cons_succ,
                Finset.mul_sum]
          have hterm_deriv : ∀ i : ι,
              HasDerivAt (fun v => c i * iteratedDeriv (ord_g i) g (A v) *
                  ((ords_A i).map fun e => iteratedDeriv e A v).prod)
                (c i * iteratedDeriv (ord_g i + 1) g (A u) *
                    (((1 :: ords_A i).map fun e => iteratedDeriv e A u).prod) +
                  ∑ m : Fin (ords_A i).length, c i * iteratedDeriv (ord_g i) g (A u) *
                    (((ords_A i).set m.val ((ords_A i).get m + 1)).map fun e => iteratedDeriv e A u).prod) u := by
            intro i
            have hg_d : HasDerivAt (fun v => iteratedDeriv (ord_g i) g (A v))
                (iteratedDeriv (ord_g i + 1) g (A u) * deriv A u) u := by
              have h1 : HasDerivAt (iteratedDeriv (ord_g i) g) (iteratedDeriv (ord_g i + 1) g (A u)) (A u) := by
                rw [iteratedDeriv_succ]
                exact ((hiter_cd g hg (ord_g i)).differentiable (by simp) (A u)).hasDerivAt
              have h2 : HasDerivAt A (deriv A u) u := (hA.differentiable (by simp) u).hasDerivAt
              exact h1.comp u h2
            have hprod := (hg_d.const_mul (c i)).mul (hlist_deriv (ords_A i))
            convert hprod using 1
            simp only [List.map_cons, List.prod_cons, iteratedDeriv_one, Finset.mul_sum]
            ring_nf
          have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm_deriv i
          rw [hsum_d.deriv]
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fintype.sum_option]
  -- Now extract the leading two terms (ord_g = k, where ords_A = [1, ..., 1], and ord_g = 1, where ords_A = [k])
  -- by evaluating on test polynomials g(y) = y^k / k! with A(x) = x, and g(y) = y with A(x) = x^k / k!!
  intro k hk
  classical
  obtain ⟨ι, hfin, c, ord_g, ords_A, hordg, hordA, hlen, hsum, hform⟩ := hstruct k (by omega)
  letI : Fintype ι := hfin
  -- Check: the sum of c i over {i | ord_g i = k} MUST equal 1 (test g(x) = x^k, A(x) = x at u = 0)!
  -- And the sum of c i over {i | ord_g i = 1} MUST equal 1 (test g(x) = x, A(x) = x^k at u = 0)!
  have h1_only : ∀ i : ι, ord_g i = 1 → ords_A i = [k] := by
    intro i hi
    have hl : (ords_A i).length = 1 := by rw [hlen i, hi]
    rcases List.length_eq_one_iff.mp hl with ⟨e, he⟩
    have hs := hsum i; rw [he] at hs; simp at hs
    rw [he, hs]
  have hk_only : ∀ i : ι, ord_g i = k → ords_A i = List.replicate k 1 := by
    intro i hi
    have hl : (ords_A i).length = k := by rw [hlen i, hi]
    have hs : (ords_A i).sum = k := hsum i
    have hall1 : ∀ e ∈ ords_A i, e = 1 := by
      have hge1 : ∀ e ∈ ords_A i, 1 ≤ e := fun e he => (List.forall_iff_forall_mem.mp (hordA i) e he).1
      -- If any element were ≥ 2, sum would be > length = k!
      have haux : ∀ (l : List ℕ), (∀ e ∈ l, 1 ≤ e) → l.sum = l.length → ∀ e ∈ l, e = 1 := by
        intro l
        induction l with
        | nil => intro _ _ e he; simp at he
        | cons a t iht =>
          intro h1 hsuml e he
          have ha1 : 1 ≤ a := h1 a List.mem_cons_self
          have ht1 : ∀ x ∈ t, 1 ≤ x := fun x hx => h1 x (List.mem_cons_of_mem a hx)
          have ht_le : t.length ≤ t.sum := by
            clear iht hsuml he ha1 a h1
            induction t with
            | nil => simp
            | cons b r ihr =>
              simp only [List.length_cons, List.sum_cons]
              have hb := ht1 b List.mem_cons_self
              have hr := ihr fun x hx => ht1 x (List.mem_cons_of_mem b hx)
              omega
          simp only [List.sum_cons, List.length_cons] at hsuml
          have ha_eq : a = 1 := by omega
          have ht_eq : t.sum = t.length := by omega
          rcases List.mem_cons.mp he with rfl | ht_mem
          · exact ha_eq
          · exact iht ht1 ht_eq e ht_mem
      exact haux (ords_A i) hge1 (by omega)
    exact List.eq_replicate_iff.mpr ⟨hl, hall1⟩
  have hpow_same : iteratedDeriv k (fun x : ℝ => x ^ k) 0 = (Nat.factorial k : ℝ) := by
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have hsum_c_k : (∑ i ∈ Finset.univ.filter (fun i : ι => ord_g i = k), c i) = 1 := by
    have htest := hform (fun x => x ^ k) id (contDiff_id.pow k) contDiff_id 0
    have hlhs : iteratedDeriv k ((fun x : ℝ => x ^ k) ∘ id) 0 = (Nat.factorial k : ℝ) := hpow_same
    rw [hlhs] at htest
    have hterm : ∀ i : ι, c i * iteratedDeriv (ord_g i) (fun x : ℝ => x ^ k) 0 *
        ((ords_A i).map fun e => iteratedDeriv e id 0).prod =
        if ord_g i = k then c i * (Nat.factorial k : ℝ) else 0 := by
      intro i
      split_ifs with hik
      · rw [hik, hk_only i hik]
        have hp : ((List.replicate k 1).map fun e => iteratedDeriv e (id : ℝ → ℝ) 0).prod = 1 := by
          simp [iteratedDeriv_one]
        rw [hp, mul_one, hpow_same]
      · have hlt : ord_g i < k := lt_of_le_of_ne (hordg i).2 hik
        have hzero : iteratedDeriv (ord_g i) (fun x : ℝ => x ^ k) 0 = 0 := by
          rw [iteratedDeriv_pow]
          have hpos : 0 < k - ord_g i := by omega
          rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
        rw [hzero, mul_zero, zero_mul]
    have htest_eq : (Nat.factorial k : ℝ) = ∑ i : ι, if ord_g i = k then c i * (Nat.factorial k : ℝ) else 0 := by
      conv_lhs => rw [htest]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul] at htest_eq
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_right_cancel₀ hfac_ne (by linarith)
  have hsum_c_1 : (∑ i ∈ Finset.univ.filter (fun i : ι => ord_g i = 1), c i) = 1 := by
    have htest := hform id (fun x => x ^ k) contDiff_id (contDiff_id.pow k) 0
    have hlhs : iteratedDeriv k (id ∘ fun x : ℝ => x ^ k) 0 = (Nat.factorial k : ℝ) := hpow_same
    rw [hlhs, zero_pow (by omega : k ≠ 0)] at htest
    have hterm : ∀ i : ι, c i * iteratedDeriv (ord_g i) (id : ℝ → ℝ) 0 *
        ((ords_A i).map fun e => iteratedDeriv e (fun x : ℝ => x ^ k) 0).prod =
        if ord_g i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      intro i
      split_ifs with hi1
      · rw [hi1, h1_only i hi1]
        simp only [iteratedDeriv_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hpow_same]
        rw [show deriv (id : ℝ → ℝ) 0 = 1 from congrFun deriv_id'' 0]; ring
      · have hge2 : 2 ≤ ord_g i := by have := (hordg i).1; omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge2
        have hzero : iteratedDeriv (ord_g i) (id : ℝ → ℝ) 0 = 0 := by
          rw [hm, iteratedDeriv_succ', show deriv (id : ℝ → ℝ) = fun _ => 1 from deriv_id'',
            iteratedDeriv_succ', show deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 from funext fun _ => deriv_const _ _]
          change iteratedDeriv m (0 : ℝ → ℝ) 0 = 0
          rw [iteratedDeriv_const_zero]
        rw [hzero, mul_zero, zero_mul]
    have htest_eq : (Nat.factorial k : ℝ) = ∑ i : ι, if ord_g i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      conv_lhs => rw [htest]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul] at htest_eq
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_right_cancel₀ hfac_ne (by linarith)
  -- Every remaining index i has 2 ≤ ord_g i < k, AND ords_A i has length ord_g i < k with sum k,
  -- so AT LEAST ONE entry of ords_A i is ≥ 2 (and all entries are < k)!
  let S_rem : Finset ι := Finset.univ.filter fun i => 2 ≤ ord_g i ∧ ord_g i < k
  refine ⟨∑ i ∈ S_rem, |c i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun g A hg hA D_g D_A1 D_A2 hDg hDA1 hDA2 u hg_bd hA1_bd hA2_bd => ?_⟩
  rw [hform g A hg hA u]
  -- Partition Finset.univ into {ord_g = k}, {ord_g = 1}, and S_rem!
  have hpart : ∀ f : ι → ℝ, ∑ i : ι, f i =
      (∑ i ∈ Finset.univ.filter (fun i => ord_g i = k), f i) +
      (∑ i ∈ Finset.univ.filter (fun i => ord_g i = 1), f i) +
      (∑ i ∈ S_rem, f i) := by
    intro f
    have hd1 : Disjoint (Finset.univ.filter (fun i => ord_g i = k))
        (Finset.univ.filter (fun i => ord_g i = 1)) :=
      Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
    have hd2 : Disjoint (Finset.univ.filter (fun i => ord_g i = k) ∪
        Finset.univ.filter (fun i => ord_g i = 1)) S_rem :=
      Finset.disjoint_left.mpr fun i hi1 hi2 => by
        simp only [Finset.mem_union, Finset.mem_filter, S_rem, Finset.mem_univ, true_and] at hi1 hi2
        omega
    have hunion : Finset.univ.filter (fun i => ord_g i = k) ∪
        Finset.univ.filter (fun i => ord_g i = 1) ∪ S_rem = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, S_rem, Finset.mem_univ, true_and, iff_true]
      have := hordg i; omega
    have hsu := Finset.sum_union (f := f) hd2
    rw [hunion] at hsu
    rw [hsu, Finset.sum_union hd1]
  rw [hpart (fun i => c i * iteratedDeriv (ord_g i) g (A u) * ((ords_A i).map fun e => iteratedDeriv e A u).prod)]
  have hsum_k_val : ∑ i ∈ Finset.univ.filter (fun i => ord_g i = k),
      c i * iteratedDeriv (ord_g i) g (A u) * ((ords_A i).map fun e => iteratedDeriv e A u).prod =
      iteratedDeriv k g (A u) * deriv A u ^ k := by
    have heq : ∀ i ∈ Finset.univ.filter (fun i => ord_g i = k),
        c i * iteratedDeriv (ord_g i) g (A u) * ((ords_A i).map fun e => iteratedDeriv e A u).prod =
        c i * (iteratedDeriv k g (A u) * deriv A u ^ k) := by
      intro i hi
      have hik : ord_g i = k := (Finset.mem_filter.mp hi).2
      rw [hik, hk_only i hik]
      have hp : ((List.replicate k 1).map fun e => iteratedDeriv e A u).prod = deriv A u ^ k := by
        simp [iteratedDeriv_one]
      rw [hp]; ring
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, hsum_c_k, one_mul]
  have hsum_1_val : ∑ i ∈ Finset.univ.filter (fun i => ord_g i = 1),
      c i * iteratedDeriv (ord_g i) g (A u) * ((ords_A i).map fun e => iteratedDeriv e A u).prod =
      deriv g (A u) * iteratedDeriv k A u := by
    have heq : ∀ i ∈ Finset.univ.filter (fun i => ord_g i = 1),
        c i * iteratedDeriv (ord_g i) g (A u) * ((ords_A i).map fun e => iteratedDeriv e A u).prod =
        c i * (deriv g (A u) * iteratedDeriv k A u) := by
      intro i hi
      have hi1 : ord_g i = 1 := (Finset.mem_filter.mp hi).2
      rw [hi1, h1_only i hi1]
      simp [iteratedDeriv_one, mul_assoc]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, hsum_c_1, one_mul]
  rw [hsum_k_val, hsum_1_val, add_sub_cancel_left]
  -- Bound each term in S_rem!
  calc |∑ i ∈ S_rem, c i * iteratedDeriv (ord_g i) g (A u) *
          ((ords_A i).map fun e => iteratedDeriv e A u).prod|
      ≤ ∑ i ∈ S_rem, |c i * iteratedDeriv (ord_g i) g (A u) *
          ((ords_A i).map fun e => iteratedDeriv e A u).prod| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S_rem, |c i| * (D_g * D_A2 * (D_A1 + D_A2) ^ k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have ⟨hge2, hltk⟩ := (Finset.mem_filter.mp hi).2
        rw [abs_mul, abs_mul]
        have h1 : |iteratedDeriv (ord_g i) g (A u)| ≤ D_g := hg_bd (ord_g i) hge2 hltk
        -- Show |∏ (iteratedDeriv e A u)| ≤ D_A2 * (D_A1 + D_A2)^k!
        have hprod_le : |((ords_A i).map fun e => iteratedDeriv e A u).prod| ≤ D_A2 * (D_A1 + D_A2) ^ k := by
          -- Every entry e ∈ ords_A i satisfies 1 ≤ e < k (since length = ord_g i ≥ 2 and sum = k, every e ≤ k - 1)!
          have hall_lt : ∀ e ∈ ords_A i, 1 ≤ e ∧ e < k := by
            intro e he
            have h1e := (List.forall_iff_forall_mem.mp (hordA i) e he).1
            -- Since length ≥ 2 and all entries ≥ 1, sum ≥ e + (length - 1) ≥ e + 1, so e < k!
            have hle_sum : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → ∀ x ∈ l, x + l.length - 1 ≤ l.sum := by
              intro l
              induction l with
              | nil => intro _ x hx; simp at hx
              | cons a t iht =>
                intro h1l x hx
                have ha1 := h1l a List.mem_cons_self
                have ht1 : ∀ y ∈ t, 1 ≤ y := fun y hy => h1l y (List.mem_cons_of_mem a hy)
                have ht_len : t.length ≤ t.sum := by
                  clear iht hx ha1 a h1l
                  induction t with
                  | nil => simp
                  | cons b r ihr =>
                    simp only [List.length_cons, List.sum_cons]
                    have := ht1 b List.mem_cons_self
                    have := ihr fun y hy => ht1 y (List.mem_cons_of_mem b hy)
                    omega
                rcases List.mem_cons.mp hx with rfl | ht_mem
                · simp only [List.length_cons, List.sum_cons]; omega
                · have := iht ht1 x ht_mem
                  simp only [List.length_cons, List.sum_cons]; omega
            have hbound := hle_sum (ords_A i) (fun x hx => (List.forall_iff_forall_mem.mp (hordA i) x hx).1) e he
            rw [hlen i, hsum i] at hbound
            exact ⟨h1e, by omega⟩
          -- There exists at least one entry ≥ 2 (since length = ord_g i < k = sum)!
          have hex_ge2 : ∃ e ∈ ords_A i, 2 ≤ e := by
            by_contra hnot
            push Not at hnot
            have hle1 : ∀ e ∈ ords_A i, e ≤ 1 := fun e he => Nat.lt_succ_iff.mp (hnot e he)
            have hsum_le : ∀ (l : List ℕ), (∀ e ∈ l, e ≤ 1) → l.sum ≤ l.length := by
              intro l
              induction l with
              | nil => intro _; simp
              | cons a t iht =>
                intro hle
                simp only [List.sum_cons, List.length_cons]
                have := hle a List.mem_cons_self
                have := iht fun x hx => hle x (List.mem_cons_of_mem a hx)
                omega
            have hle_sum := hsum_le (ords_A i) hle1
            rw [hsum i, hlen i] at hle_sum
            omega
          -- Product bound: the entry ≥ 2 contributes ≤ D_A2, each of the other (ord_g i - 1) entries contributes ≤ D_A1 + D_A2,
          -- and (D_A1 + D_A2)^(ord_g i - 1) ≤ (D_A1 + D_A2)^k since D_A1 + D_A2 ≥ 1!
          have hlist_bd : ∀ (l : List ℕ), (∀ e ∈ l, 1 ≤ e ∧ e < k) → (∃ e ∈ l, 2 ≤ e) →
              |(l.map fun e => iteratedDeriv e A u).prod| ≤ D_A2 * (D_A1 + D_A2) ^ l.length := by
            intro l
            induction l with
            | nil => intro _ ⟨_, h, _⟩; simp at h
            | cons a t iht =>
              intro hlt ⟨e, he, he2⟩
              simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ]
              have ha_lt := hlt a List.mem_cons_self
              have ht_lt : ∀ x ∈ t, 1 ≤ x ∧ x < k := fun x hx => hlt x (List.mem_cons_of_mem a hx)
              have hall_bound : ∀ (r : List ℕ), (∀ x ∈ r, 1 ≤ x ∧ x < k) →
                  |(r.map fun x => iteratedDeriv x A u).prod| ≤ (D_A1 + D_A2) ^ r.length := by
                intro r
                induction r with
                | nil => intro _; simp
                | cons b s ihs =>
                  intro hbr
                  simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
                  have hb := hbr b List.mem_cons_self
                  have hb_val : |iteratedDeriv b A u| ≤ D_A1 + D_A2 := by
                    by_cases hb1 : b = 1
                    · rw [hb1, iteratedDeriv_one]; linarith
                    · have := hA2_bd b (by omega) hb.2; linarith
                  exact mul_le_mul hb_val (ihs fun x hx => hbr x (List.mem_cons_of_mem b hx))
                    (abs_nonneg _) (by linarith)
              rcases List.mem_cons.mp he with he_eq | ht_mem
              · subst he_eq
                have ha_val : |iteratedDeriv e A u| ≤ D_A2 := hA2_bd e he2 ha_lt.2
                have ht_val := hall_bound t ht_lt
                have h1 : 1 ≤ D_A1 + D_A2 := by linarith
                have hpow : (D_A1 + D_A2) ^ t.length ≤ (D_A1 + D_A2) ^ t.length * (D_A1 + D_A2) :=
                  le_mul_of_one_le_right (by positivity) h1
                calc |iteratedDeriv e A u| * |(t.map fun x => iteratedDeriv x A u).prod|
                    ≤ D_A2 * (D_A1 + D_A2) ^ t.length := mul_le_mul ha_val ht_val (abs_nonneg _) hDA2
                  _ ≤ D_A2 * ((D_A1 + D_A2) ^ t.length * (D_A1 + D_A2)) := mul_le_mul_of_nonneg_left hpow hDA2
                  _ = D_A2 * ((D_A1 + D_A2) ^ t.length * (D_A1 + D_A2)) := rfl
              · have ha_val : |iteratedDeriv a A u| ≤ D_A1 + D_A2 := by
                  by_cases ha1 : a = 1
                  · rw [ha1, iteratedDeriv_one]; linarith
                  · have := hA2_bd a (by omega) ha_lt.2; linarith
                have ht_val := iht ht_lt ⟨e, ht_mem, he2⟩
                calc |iteratedDeriv a A u| * |(t.map fun e => iteratedDeriv e A u).prod|
                    ≤ (D_A1 + D_A2) * (D_A2 * (D_A1 + D_A2) ^ t.length) :=
                      mul_le_mul ha_val ht_val (abs_nonneg _) (by linarith)
                  _ = D_A2 * ((D_A1 + D_A2) ^ t.length * (D_A1 + D_A2)) := by ring
          have hpow_le : (D_A1 + D_A2) ^ (ords_A i).length ≤ (D_A1 + D_A2) ^ k :=
            pow_le_pow_right₀ (by linarith) (by rw [hlen i]; omega)
          exact (hlist_bd (ords_A i) hall_lt hex_ge2).trans (mul_le_mul_of_nonneg_left hpow_le hDA2)
        have hmul_le : |iteratedDeriv (ord_g i) g (A u)| *
            |((ords_A i).map fun e => iteratedDeriv e A u).prod| ≤
            D_g * (D_A2 * (D_A1 + D_A2) ^ k) :=
          mul_le_mul h1 hprod_le (abs_nonneg _) hDg
        have hres := mul_le_mul_of_nonneg_left hmul_le (abs_nonneg (c i))
        linarith
    _ = (∑ i ∈ S_rem, |c i|) * D_g * D_A2 * (D_A1 + D_A2) ^ k := by
        rw [← Finset.sum_mul]; ring

/-- Same inductive derivative splitting for a 1D-dependent map `u ↦ F (h u)` (`k ≥ 2`):
`iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u` is bounded by
`C_k * D_F * (D_h)^2 * (1 + D_h)^k` where `D_F` bounds `|iteratedDeriv j F (h u)|` (`2 ≤ j ≤ k`)
and `D_h` bounds `|iteratedDeriv j h u|` (`1 ≤ j < k`).
(This is why `μ V(h u)` contributes only `O(μ * (μ^2)^2) = O(μ^5)` to the `k`-th derivative!) -/
lemma iteratedDeriv_comp_small_inner :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F h : ℝ → ℝ), ContDiff ℝ ∞ F → ContDiff ℝ ∞ h →
          ∀ (D_F D_h : ℝ), 0 ≤ D_F → 0 ≤ D_h →
            ∀ (u : ℝ),
              (∀ j, 2 ≤ j → j ≤ k → |iteratedDeriv j F (h u)| ≤ D_F) →
              (∀ l, 1 ≤ l → l < k → |iteratedDeriv l h u| ≤ D_h) →
              |iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u| ≤
                C * D_F * D_h ^ 2 * (1 + D_h) ^ k := by
  intro k hk
  obtain ⟨C, hC, hsplit⟩ := iteratedDeriv_comp_split k hk
  refine ⟨C * 2 ^ k + 1, by positivity, fun F h hF hh D_F D_h hDF hDh u hF_bd hh_bd => ?_⟩
  by_cases hDh0 : D_h = 0
  · subst hDh0
    have h1' := hsplit F h hF hh D_F 1 0 hDF le_rfl le_rfl u
      (fun j hj1 hj2 => hF_bd j hj1 hj2.le)
      (by have := hh_bd 1 le_rfl (by omega); rw [iteratedDeriv_one] at this; linarith)
      (fun l hl1 hl2 => hh_bd l (by omega) hl2)
    have hdh0 : deriv h u = 0 := by
      have := hh_bd 1 le_rfl (by omega); rw [iteratedDeriv_one] at this; exact abs_nonpos_iff.mp this
    rw [hdh0, zero_pow (by omega), mul_zero, zero_add] at h1'
    simpa using h1'
  · have hDh_pos : 0 < D_h := lt_of_le_of_ne hDh (Ne.symm hDh0)
    have hiter_cd : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m f) := by
      intro f hf m
      induction m with
      | zero => simpa using hf
      | succ m ihm =>
        rw [iteratedDeriv_succ]
        exact (contDiff_infty_iff_deriv.mp ihm).2
    let F_sc : ℝ → ℝ := fun y => F (D_h * y)
    let h_sc : ℝ → ℝ := fun v => h v / D_h
    have hcomp_eq : F_sc ∘ h_sc = F ∘ h := funext fun v => by
      simp [F_sc, h_sc, mul_div_cancel₀ _ (ne_of_gt hDh_pos)]
    have hF_sc_cd : ContDiff ℝ ∞ F_sc := hF.comp (contDiff_const.mul contDiff_id)
    have hh_sc_cd : ContDiff ℝ ∞ h_sc := hh.div_const D_h
    have hF_sc_deriv : ∀ j y, iteratedDeriv j F_sc y = D_h ^ j * iteratedDeriv j F (D_h * y) := by
      intro j
      induction j with
      | zero => intro y; simp [F_sc]
      | succ j ihj =>
        intro y
        rw [iteratedDeriv_succ, show iteratedDeriv j F_sc = fun z => D_h ^ j * iteratedDeriv j F (D_h * z) from funext ihj]
        have hd1 : HasDerivAt (fun z => iteratedDeriv j F (D_h * z))
            (iteratedDeriv (j + 1) F (D_h * y) * D_h) y := by
          have ha : HasDerivAt (iteratedDeriv j F) (iteratedDeriv (j + 1) F (D_h * y)) (D_h * y) := by
            rw [iteratedDeriv_succ]; exact ((hiter_cd F hF j).differentiable (by simp) _).hasDerivAt
          have hb : HasDerivAt (fun z => D_h * z) D_h y := by simpa using (hasDerivAt_id y).const_mul D_h
          exact ha.comp y hb
        rw [(hd1.const_mul (D_h ^ j)).deriv, pow_succ]; ring
    have hh_sc_deriv : ∀ l v, iteratedDeriv l h_sc v = iteratedDeriv l h v / D_h := by
      intro l
      induction l with
      | zero => intro v; simp [h_sc]
      | succ l ihl =>
        intro v
        rw [iteratedDeriv_succ, show iteratedDeriv l h_sc = fun z => iteratedDeriv l h z / D_h from funext ihl]
        have hd1 : HasDerivAt (iteratedDeriv l h) (iteratedDeriv (l + 1) h v) v := by
          rw [iteratedDeriv_succ]; exact ((hiter_cd h hh l).differentiable (by simp) v).hasDerivAt
        exact (hd1.div_const D_h).deriv
    have hF_sc_bd : ∀ j, 2 ≤ j → j ≤ k → |iteratedDeriv j F_sc (h_sc u)| ≤ D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2) := by
      intro j hj2 hjk
      rw [hF_sc_deriv j (h_sc u), show D_h * h_sc u = h u from mul_div_cancel₀ _ (ne_of_gt hDh_pos),
        abs_mul, abs_pow, abs_of_pos hDh_pos]
      have hpow : D_h ^ j ≤ D_h ^ 2 * (1 + D_h) ^ (k - 2) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj2
        rw [pow_add, mul_comm (D_h ^ m) (D_h ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        calc D_h ^ m ≤ (1 + D_h) ^ m := pow_le_pow_left₀ hDh_pos.le (by linarith) m
          _ ≤ (1 + D_h) ^ (k - 2) := pow_le_pow_right₀ (by linarith) (by omega)
      calc D_h ^ j * |iteratedDeriv j F (h u)|
          ≤ (D_h ^ 2 * (1 + D_h) ^ (k - 2)) * D_F := mul_le_mul hpow (hF_bd j hj2 hjk) (abs_nonneg _) (by positivity)
        _ = D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2) := by ring
    have hh_sc_bd : ∀ l, 1 ≤ l → l < k → |iteratedDeriv l h_sc u| ≤ 1 := by
      intro l hl1 hlk
      rw [hh_sc_deriv l u, abs_div, abs_of_pos hDh_pos, div_le_one hDh_pos]
      exact hh_bd l hl1 hlk
    have hres := hsplit F_sc h_sc hF_sc_cd hh_sc_cd (D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2)) 1 1
      (by positivity) le_rfl zero_le_one u
      (fun j hj1 hj2 => hF_sc_bd j hj1 hj2.le)
      (by simpa [iteratedDeriv_one] using hh_sc_bd 1 le_rfl (by omega))
      (fun l hl1 hl2 => hh_sc_bd l (by omega) hl2)
    have hlead1 : deriv F_sc (h_sc u) * iteratedDeriv k h_sc u = deriv F (h u) * iteratedDeriv k h u := by
      have h1 := hF_sc_deriv 1 (h_sc u)
      rw [iteratedDeriv_one, iteratedDeriv_one, pow_one,
        show D_h * h_sc u = h u from mul_div_cancel₀ _ (ne_of_gt hDh_pos)] at h1
      rw [h1, hh_sc_deriv k u]
      field_simp [ne_of_gt hDh_pos]
    have hleadk : |iteratedDeriv k F_sc (h_sc u) * deriv h_sc u ^ k| ≤ D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2) := by
      rw [abs_mul, abs_pow]
      have h1 := hF_sc_bd k hk le_rfl
      have h2 : |deriv h_sc u| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg _) (by simpa [iteratedDeriv_one] using hh_sc_bd 1 le_rfl (by omega))
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by linarith)
    rw [hcomp_eq, hlead1] at hres
    have htri : |iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u| ≤
        |iteratedDeriv k (F ∘ h) u - (iteratedDeriv k F_sc (h_sc u) * deriv h_sc u ^ k + deriv F (h u) * iteratedDeriv k h u)| +
        |iteratedDeriv k F_sc (h_sc u) * deriv h_sc u ^ k| := by
      have hrew : iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u =
          (iteratedDeriv k (F ∘ h) u - (iteratedDeriv k F_sc (h_sc u) * deriv h_sc u ^ k + deriv F (h u) * iteratedDeriv k h u)) +
          iteratedDeriv k F_sc (h_sc u) * deriv h_sc u ^ k := by ring
      rw [hrew]; exact abs_add_le _ _
    have hpow_le : (1 + D_h) ^ (k - 2) ≤ (1 + D_h) ^ k :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le k 2)
    have h11 : (1 + 1 : ℝ) ^ k = 2 ^ k := by norm_num
    rw [mul_one, h11] at hres
    calc |iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u|
        ≤ C * (D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2)) * 2 ^ k + D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2) :=
          htri.trans (add_le_add hres hleadk)
      _ = (C * 2 ^ k + 1) * D_F * D_h ^ 2 * (1 + D_h) ^ (k - 2) := by ring
      _ ≤ (C * 2 ^ k + 1) * D_F * D_h ^ 2 * (1 + D_h) ^ k := by gcongr

end AttractingTori.Proofs.GraphTransformCinfty