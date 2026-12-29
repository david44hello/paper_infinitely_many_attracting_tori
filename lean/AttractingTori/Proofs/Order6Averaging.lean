-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingReturn
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.Order6Averaging

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex
open AttractingTori.Proofs.AveragingCore AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.SeriesLimits AttractingTori.Proofs.SeriesLimits6a

/-!
# Order-6 Holomorphic Averaging & `2π`-Return Map (Sections 2a/b/c & 6a)

Using the holomorphic Wiener algebra `WPoly` from `AveragingReturn`, this module builds:
1. **1D Cauchy Taylor Remainder** (`norm_taylor_remainder_le`): for holomorphic `g` on `ball 0 R`
   (`R ≥ 2`, `‖g‖ ≤ M`), `‖g 1 - ∑_{k < d} g^{(k)}(0) / k!‖ ≤ 2 M / R^d`.
2. **Multivariate `t`-Taylor formula for `WPoly.eval`**: `iteratedDeriv k (t ↦ F.eval θ (φ + t Δφ) (s + t Δs) c) 0`
   equals `∑_{a ≤ k} (k choose a) (∂_φ^a ∂_s^{k-a} F).eval θ φ s c * Δφ^a * Δs^{k-a}`.
3. **Graded `z`-series algebra (`ZSeries`)**: `zMul`, `zPow`, `zEvalPoly`, handling all degree-`≤ 6`
   truncations and omitted `≥ 7` tails uniformly.
4. **Order-6 Averaging Recursion (`order6_averaging`)**: constructs `U_1..U_6` and `A_2..A_6`
   for ANY `(h, v₂)` with `h` at `J = 1` (`O(η)`) and `v₂` at `J = 0` (`O(η^2)`), proves
   exact cancellation of `z^0..z^6` in the defect, exact `A_2^s = v₂ + ⟨h_s u⟩` (with `⟨h_φ v⟩ = 0`),
   and `O(η^7)` holomorphic defect bound on a complex `(φ, s, c)` polydisc!
5. **System 1 (`polyField3D`) & System 2 (`hopfPolyField`) instantiations**: connects `A_2^s`
   to `altSumN` (→ `F_alt`) and `singleSumN` (→ `F_cot`), and integrates the pulled-back ODE
   over `θ ∈ [0, 2π]` via `ODEFlows` + Gronwall to obtain the `2π`-return maps with full `C^k` bounds!
-/

/-! ### 1. 1D Cauchy Taylor Remainder -/

/-- Cauchy integral formula for `k`-th derivative divided by `k!`:
for `g` holomorphic on `closedBall 0 r` (`r > 0`) and `w ∈ ball 0 r`,
`iteratedDeriv k g w / k! = (2πi)⁻¹ * ∮ z in C(0, r), (z - w)^(-(k+1)) * g z`. -/
lemma iteratedDeriv_div_factorial_eq_circleIntegral {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) (k : ℕ) :
    ∀ w ∈ ball (0 : ℂ) r,
      iteratedDeriv k g w / (k.factorial : ℂ) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), (z - w) ^ (-(k + 1 : ℤ)) * g z := by
  have hint : CircleIntegrable g 0 r :=
    (hg.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  induction k with
  | zero =>
    intro w hw
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.cast_zero, zero_add, zpow_neg_one]
    have hci := hg.circleIntegral_sub_inv_smul hw
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hci' : (∮ z in C(0, r), (z - w)⁻¹ * g z) = (2 * Real.pi * Complex.I : ℂ) * g w := by
      simpa [smul_eq_mul] using hci
    rw [hci', inv_mul_cancel_left₀ h2pi]
  | succ k ih =>
    intro w hw
    have hnhds : ball (0 : ℂ) r ∈ nhds w := isOpen_ball.mem_nhds hw
    have heq_ev : (fun x => iteratedDeriv k g x) =ᶠ[nhds w]
        fun x => (k.factorial : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), (z - x) ^ (-(k + 1 : ℤ)) * g z) := by
      filter_upwards [hnhds] with x hx
      have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [← ih x hx, mul_div_cancel₀ _ hfac]
    have hw_not : w ∉ sphere (0 : ℂ) |r| := by
      rw [abs_of_pos hr, mem_sphere_iff_norm, sub_zero]
      exact ne_of_lt (by simpa [mem_ball, dist_eq_norm] using hw)
    have hderiv_ci := Complex.hasDerivAt_circleIntegral_sub_zpow_smul (n := -(k + 1 : ℤ)) hint hw_not
    have hderiv_ci' : HasDerivAt (fun x => ∮ z in C(0, r), (z - x) ^ (-(k + 1 : ℤ)) * g z)
        (((k + 1 : ℕ) : ℂ) * ∮ z in C(0, r), (z - w) ^ (-((k + 1 : ℕ) + 1 : ℤ)) * g z) w := by
      have hexp : (-(k + 1 : ℤ) - 1) = -((k + 1 : ℕ) + 1 : ℤ) := by push_cast; ring
      refine (hderiv_ci.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [smul_eq_mul])).congr_deriv ?_
      simp only [smul_eq_mul, hexp, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        neg_neg, Nat.cast_add, Nat.cast_one]
    have hderiv_iter : HasDerivAt (iteratedDeriv k g)
        ((k.factorial : ℂ) * ((2 * Real.pi * Complex.I : ℂ)⁻¹ *
          (((k + 1 : ℕ) : ℂ) * ∮ z in C(0, r), (z - w) ^ (-((k + 1 : ℕ) + 1 : ℤ)) * g z))) w :=
      ((hderiv_ci'.const_mul (2 * Real.pi * Complex.I : ℂ)⁻¹).const_mul (k.factorial : ℂ)).congr_of_eventuallyEq
        heq_ev
    rw [iteratedDeriv_succ, hderiv_iter.deriv]
    have hfac_succ : (((k + 1).factorial : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    rw [hfac_succ]
    field_simp [hne]

/-- **1D Cauchy Taylor Remainder Bound**: if `g : ℂ → ℂ` is holomorphic on `ball 0 R` with `2 ≤ R`
and `‖g z‖ ≤ M` (`0 ≤ M`) on `ball 0 R`, then for every `d : ℕ`,
`‖g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / k!‖ ≤ 2 * M / R ^ d`! -/
theorem norm_taylor_remainder_le {g : ℂ → ℂ} {R M : ℝ} (hR : 2 ≤ R) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hbd : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ M) (d : ℕ) :
    ‖g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ≤ 2 * M / R ^ d := by
  -- For every r ∈ (1, R), prove the bound ≤ M * r / (r^d * (r - 1)), then take r → R⁻!
  have hstep : ∀ r : ℝ, 1 < r → r < R →
      ‖g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ≤
        M * r / (r ^ d * (r - 1)) := by
    intro r hr1 hrR
    have hr0 : 0 < r := by linarith
    have hg_cl : DifferentiableOn ℂ g (closedBall 0 r) :=
      hg.mono (closedBall_subset_ball hrR)
    have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_eq_norm] using hr1
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr0
    have hg1 : g 1 = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, r), (z - 1)⁻¹ * g z := by
      simpa using iteratedDeriv_div_factorial_eq_circleIntegral hr0 hg_cl 0 1 h1_mem
    have hgk : ∀ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ z in C(0, r), z ^ (-(k + 1 : ℤ)) * g z := fun k _ => by
      simpa [sub_zero] using iteratedDeriv_div_factorial_eq_circleIntegral hr0 hg_cl k 0 h0_mem
    have hci_int : ∀ k : ℕ, CircleIntegrable (fun z => z ^ (-(k + 1 : ℤ)) * g z) 0 r := fun k => by
      have hc : ContinuousOn (fun z => z ^ (-(k + 1 : ℤ)) * g z) (sphere 0 r) := by
        refine ContinuousOn.mul ?_ (hg_cl.continuousOn.mono sphere_subset_closedBall)
        refine ContinuousOn.zpow₀ continuousOn_id _ fun z hz => Or.inl ?_
        have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
        exact norm_pos_iff.mp (hzn.symm ▸ hr0)
      exact hc.circleIntegrable hr0.le
    have hci_1 : CircleIntegrable (fun z => (z - 1)⁻¹ * g z) 0 r := by
      have hc : ContinuousOn (fun z => (z - 1)⁻¹ * g z) (sphere 0 r) := by
        refine ContinuousOn.mul ?_ (hg_cl.continuousOn.mono sphere_subset_closedBall)
        refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => ?_
        have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
        intro h0
        have : z = 1 := sub_eq_zero.mp h0
        rw [this, norm_one] at hzn; linarith
      exact hc.circleIntegrable hr0.le
    have hci_sum : CircleIntegrable (fun z => ∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * g z) 0 r := by
      have heq : (fun z => ∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * g z) =
          ∑ k ∈ Finset.range d, (fun z => z ^ (-(k + 1 : ℤ)) * g z) := by ext z; simp
      rw [heq]; exact CircleIntegrable.sum (Finset.range d) (fun k _ => hci_int k)
    have hsum_ci : (∑ k ∈ Finset.range d, ∮ z in C(0, r), z ^ (-(k + 1 : ℤ)) * g z) =
        ∮ z in C(0, r), (∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * g z) := by
      clear hgk hci_sum
      induction d with
      | zero => simp [circleIntegral]
      | succ m ihm =>
        have hci_m : CircleIntegrable (fun z => ∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * g z) 0 r := by
          have heq : (fun z => ∑ k ∈ Finset.range m, z ^ (-(k + 1 : ℤ)) * g z) =
              ∑ k ∈ Finset.range m, (fun z => z ^ (-(k + 1 : ℤ)) * g z) := by ext z; simp
          rw [heq]; exact CircleIntegrable.sum (Finset.range m) (fun k _ => hci_int k)
        rw [Finset.sum_range_succ, ihm]
        simp_rw [Finset.sum_range_succ]
        exact (circleIntegral.integral_add hci_m (hci_int m)).symm
    have hdiff_ci : (∮ z in C(0, r), (z - 1)⁻¹ * g z) -
        (∮ z in C(0, r), ∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * g z) =
        ∮ z in C(0, r), ((z - 1)⁻¹ * g z - ∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * g z) :=
      (circleIntegral.integral_sub hci_1 hci_sum).symm
    have hrem_eq : g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ z in C(0, r), ((z ^ d * (z - 1))⁻¹ * g z) := by
      rw [hg1, Finset.sum_congr rfl hgk, ← Finset.mul_sum, ← mul_sub, hsum_ci, hdiff_ci]
      congr 1
      refine circleIntegral.integral_congr hr0.le fun z hz => ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (hzn.symm ▸ hr0)
      have hz1 : z - 1 ≠ 0 := fun h0 => by
        have : z = 1 := sub_eq_zero.mp h0; rw [this, norm_one] at hzn; linarith
      rw [← Finset.sum_mul, ← sub_mul]
      congr 1
      -- Algebraic identity: (z - 1)⁻¹ - ∑_{k < d} z^{-(k+1)} = (z^d * (z - 1))⁻¹!
      have hgeom : (∑ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ))) * (z ^ d * (z - 1)) = z ^ d - 1 := by
        rw [Finset.sum_mul]
        have hterm : ∀ k ∈ Finset.range d, z ^ (-(k + 1 : ℤ)) * (z ^ d * (z - 1)) =
            z ^ (d - 1 - k) * (z - 1) := fun k hk => by
          have hk' : k < d := Finset.mem_range.mp hk
          have hpow : z ^ (-(k + 1 : ℤ)) * z ^ d = z ^ (d - 1 - k) := by
            rw [← zpow_natCast z d, ← zpow_add₀ hz0, ← zpow_natCast z (d - 1 - k)]
            congr 1; omega
          rw [← mul_assoc, hpow]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
        -- Reindex k ↦ d - 1 - k!
        have hbij : ∑ k ∈ Finset.range d, z ^ (d - 1 - k) = ∑ m ∈ Finset.range d, z ^ m :=
          Finset.sum_bij (fun k _ => d - 1 - k)
            (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
            (fun a ha b hb h => by
              have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
            (fun m hm => ⟨d - 1 - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
              by have := Finset.mem_range.mp hm; omega⟩)
            (fun _ _ => rfl)
        rw [hbij, geom_sum_mul]
      have hzd : z ^ d ≠ 0 := pow_ne_zero d hz0
      have hprod_ne : z ^ d * (z - 1) ≠ 0 := mul_ne_zero hzd hz1
      apply mul_right_cancel₀ hprod_ne
      rw [sub_mul, hgeom, inv_mul_cancel₀ hprod_ne]
      calc (z - 1)⁻¹ * (z ^ d * (z - 1)) - (z ^ d - 1)
          = z ^ d * ((z - 1)⁻¹ * (z - 1)) - (z ^ d - 1) := by ring
        _ = z ^ d * 1 - (z ^ d - 1) := by rw [inv_mul_cancel₀ hz1]
        _ = 1 := by ring
    rw [hrem_eq, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hci_bd : ‖∮ z in C(0, r), ((z ^ d * (z - 1))⁻¹ * g z)‖ ≤
        2 * Real.pi * r * (M / (r ^ d * (r - 1))) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr0.le fun z hz => ?_
      have hzn : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
      have hz_ball : z ∈ ball (0 : ℂ) R := by
        simpa [mem_ball, dist_eq_norm, hzn] using hrR
      have hz1_lb : r - 1 ≤ ‖z - 1‖ := by
        have := norm_sub_norm_le z (1 : ℂ)
        rw [hzn, norm_one] at this; exact this
      rw [norm_mul, norm_inv, norm_mul, norm_pow, hzn]
      calc (r ^ d * ‖z - 1‖)⁻¹ * ‖g z‖
          = ‖g z‖ / (r ^ d * ‖z - 1‖) := by rw [inv_mul_eq_div]
        _ ≤ M / (r ^ d * (r - 1)) :=
            div_le_div₀ hM (hbd z hz_ball) (mul_pos (pow_pos hr0 d) (by linarith))
              (mul_le_mul_of_nonneg_left hz1_lb (pow_nonneg hr0.le d))
    calc (2 * Real.pi)⁻¹ * ‖∮ z in C(0, r), ((z ^ d * (z - 1))⁻¹ * g z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (M / (r ^ d * (r - 1)))) :=
          mul_le_mul_of_nonneg_left hci_bd (by positivity)
      _ = M * r / (r ^ d * (r - 1)) := by
          have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
          field_simp [hpi]
  -- Take the limit as r → R⁻ using r_n = R - 1 / (n + 2)!
  have hseq : ∀ n : ℕ, ‖g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ≤
      M * (R - 1 / ((n : ℝ) + 2)) / ((R - 1 / ((n : ℝ) + 2)) ^ d * ((R - 1 / ((n : ℝ) + 2)) - 1)) := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact hstep (R - 1 / ((n : ℝ) + 2)) (by linarith) (by linarith)
  have htend_r : Filter.Tendsto (fun n : ℕ => R - 1 / ((n : ℝ) + 2)) atTop (nhds R) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, one_div]; push_cast; ring_nf
    simpa using tendsto_const_nhds.sub h0
  have htend_rhs : Filter.Tendsto (fun n : ℕ =>
      M * (R - 1 / ((n : ℝ) + 2)) / ((R - 1 / ((n : ℝ) + 2)) ^ d * ((R - 1 / ((n : ℝ) + 2)) - 1)))
      atTop (nhds (M * R / (R ^ d * (R - 1)))) := by
    refine (tendsto_const_nhds.mul htend_r).div ((htend_r.pow d).mul (htend_r.sub tendsto_const_nhds)) ?_
    exact ne_of_gt (mul_pos (pow_pos (by linarith) d) (by linarith))
  have hlim : ‖g 1 - ∑ k ∈ Finset.range d, iteratedDeriv k g 0 / (k.factorial : ℂ)‖ ≤
      M * R / (R ^ d * (R - 1)) :=
    ge_of_tendsto htend_rhs (Filter.Eventually.of_forall hseq)
  refine hlim.trans ?_
  -- Since R ≥ 2, R / (R - 1) ≤ 2!
  have hR_ratio : R / (R - 1) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  calc M * R / (R ^ d * (R - 1))
      = (R / (R - 1)) * (M / R ^ d) := by field_simp [ne_of_gt (pow_pos (by linarith : 0 < R) d), ne_of_gt (by linarith : 0 < R - 1)]
    _ ≤ 2 * (M / R ^ d) := mul_le_mul_of_nonneg_right hR_ratio (div_nonneg hM (pow_nonneg (by linarith) d))
    _ = 2 * M / R ^ d := by ring

/-! ### 2. Iterated derivatives of `WPoly` and `t`-Taylor formula along `(φ + t Δφ, s + t Δs)` -/

section WPolyTaylor

variable {s₀ c₀ rad : ℝ} {J : ℕ}

/-- `a`-th `φ`-derivative of a `WPoly` (`wnorm ≤ (2 J)^a * F.wnorm`). -/
noncomputable def iterDPhi : ℕ → WPoly s₀ c₀ rad J → WPoly s₀ c₀ rad J
  | 0, F => F
  | a + 1, F => (iterDPhi a F).dPhi

lemma wnorm_iterDPhi_le (a : ℕ) (F : WPoly s₀ c₀ rad J) :
    (iterDPhi a F).wnorm ≤ (2 * (J : ℝ)) ^ a * F.wnorm := by
  induction a with
  | zero => simp [iterDPhi]
  | succ a ih =>
    simp only [iterDPhi, pow_succ]
    calc ((iterDPhi a F).dPhi).wnorm
        ≤ 2 * (J : ℝ) * (iterDPhi a F).wnorm := (iterDPhi a F).wnorm_dPhi_le
      _ ≤ 2 * (J : ℝ) * ((2 * (J : ℝ)) ^ a * F.wnorm) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (2 * (J : ℝ)) ^ a * (2 * (J : ℝ)) * F.wnorm := by ring

/-- `b`-th `s`-derivative of a `WPoly` on a linearly shrunk disc `rad - b * step` (`step > 0`). -/
noncomputable def iterDS {rad : ℝ} {J : ℕ} (step : ℝ) (hstep : 0 < step) :
    (b : ℕ) → (hb : (b : ℝ) * step < rad) → WPoly s₀ c₀ rad J →
      WPoly s₀ c₀ (rad - (b : ℝ) * step) J
  | 0, _, F => F.shrink (by simp)
  | b + 1, hb, F =>
    have hb' : (b : ℝ) * step < rad := by
      have : ((b + 1 : ℕ) : ℝ) * step = (b : ℝ) * step + step := by push_cast; ring
      linarith
    have hR : 0 < rad - (b : ℝ) * step := sub_pos.mpr hb'
    have hrR : rad - ((b + 1 : ℕ) : ℝ) * step < rad - (b : ℝ) * step := by
      have : ((b + 1 : ℕ) : ℝ) * step = (b : ℝ) * step + step := by push_cast; ring
      linarith
    (iterDS step hstep b hb' F).dS hR hrR

lemma wnorm_iterDS_le {rad : ℝ} {J : ℕ} (step : ℝ) (hstep : 0 < step) (b : ℕ)
    (hb : (b : ℝ) * step < rad) (F : WPoly s₀ c₀ rad J) :
    (iterDS step hstep b hb F).wnorm ≤ F.wnorm / step ^ b := by
  induction b with
  | zero =>
    simp only [iterDS, pow_zero, div_one]
    exact le_refl _
  | succ b ih =>
    have hb' : (b : ℝ) * step < rad := by
      have : ((b + 1 : ℕ) : ℝ) * step = (b : ℝ) * step + step := by push_cast; ring
      linarith
    have hR : 0 < rad - (b : ℝ) * step := sub_pos.mpr hb'
    have hrR : rad - ((b + 1 : ℕ) : ℝ) * step < rad - (b : ℝ) * step := by
      have : ((b + 1 : ℕ) : ℝ) * step = (b : ℝ) * step + step := by push_cast; ring
      linarith
    have hgap : (rad - (b : ℝ) * step) - (rad - ((b + 1 : ℕ) : ℝ) * step) = step := by
      push_cast; ring
    calc (iterDS step hstep (b + 1) hb F).wnorm
        ≤ (iterDS step hstep b hb' F).wnorm / ((rad - (b : ℝ) * step) - (rad - ((b + 1 : ℕ) : ℝ) * step)) :=
          (iterDS step hstep b hb' F).wnorm_dS_le hR hrR
      _ = (iterDS step hstep b hb' F).wnorm / step := by rw [hgap]
      _ ≤ (F.wnorm / step ^ b) / step := div_le_div_of_nonneg_right (ih hb') hstep.le
      _ = F.wnorm / step ^ (b + 1) := by rw [div_div, pow_succ]

/-- Explicit coefficient formula for `iterDPhi a F`. -/
lemma iterDPhi_coeff (a : ℕ) (F : WPoly s₀ c₀ rad J) (n j : ℤ) (s c : ℂ) :
    (iterDPhi a F).coeff n j s c = (2 * Complex.I * (j : ℂ)) ^ a * F.coeff n j s c := by
  induction a with
  | zero => simp [iterDPhi]
  | succ a ih =>
    simp only [iterDPhi, WPoly.dPhi, ih, pow_succ]
    ring

/-- `iterDPhi a` and `dS` commute on `eval` (and in fact on every coefficient!). -/
lemma iterDPhi_dS_eval_eq (a : ℕ) (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hR : 0 < rad) (hrR : rad' < rad)
    (θ φ s c : ℂ) :
    ((iterDPhi a F).dS hR hrR).eval θ φ s c = (iterDPhi a (F.dS hR hrR)).eval θ φ s c := by
  unfold WPoly.eval
  congr 1; ext n; refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [WPoly.dS, iterDPhi_coeff]
  dsimp only
  have hfun : (fun z => (iterDPhi a F).coeff n j z c) =
      fun z => (2 * Complex.I * (j : ℂ)) ^ a * F.coeff n j z c :=
    funext fun z => iterDPhi_coeff a F n j z c
  rw [hfun, deriv_const_mul_field]
  rfl

/-- `iterDS` respects `b` equality on `eval`. -/
lemma iterDS_eval_congr {rad : ℝ} {J : ℕ} (step : ℝ) (hstep : 0 < step)
    {b₁ b₂ : ℕ} (hEq : b₁ = b₂) (hb₁ : (b₁ : ℝ) * step < rad) (hb₂ : (b₂ : ℝ) * step < rad)
    (a : ℕ) (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    (iterDPhi a (iterDS step hstep b₁ hb₁ F)).eval θ φ s c =
      (iterDPhi a (iterDS step hstep b₂ hb₂ F)).eval θ φ s c := by
  subst hEq; rfl

/-- Differentiation along the complex line `t ↦ F.eval θ (φ + t Δφ) (s + t Δs) c`! -/
lemma hasDerivAt_eval_line (F : WPoly s₀ c₀ rad J) {rad' : ℝ} (hR : 0 < rad) (hrR : rad' < rad)
    (θ : ℝ) (φ s c Δφ Δs : ℂ) {R_t : ℝ} (_hRt : 0 < R_t)
    (hc : c ∈ ball (c₀ : ℂ) rad')
    (hs_line : ∀ t ∈ ball (0 : ℂ) R_t, s + t * Δs ∈ ball (s₀ : ℂ) rad') :
    ∀ t ∈ ball (0 : ℂ) R_t,
      HasDerivAt (fun z : ℂ => F.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c)
        (Δφ * F.dPhi.eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c +
          Δs * (F.dS hR hrR).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c) t := by
  intro t ht
  have hc_big : c ∈ ball (c₀ : ℂ) rad := ball_subset_ball hrR.le hc
  let δ_line : ℝ := |φ.im| + R_t * ‖Δφ‖
  have hM : Summable (fun n : ℤ => Real.exp (2 * (J : ℝ) * δ_line) *
      ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j) :=
    F.summable_maj_sum.mul_left _
  have hbd : ∀ n : ℤ, ∀ z ∈ ball (0 : ℂ) R_t,
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j (s + z * Δs) c *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + z * Δφ)))‖ ≤
      Real.exp (2 * (J : ℝ) * δ_line) * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.maj n j := by
    intro n z hz
    have hφ_im : |(φ + z * Δφ).im| ≤ δ_line := by
      have hz_lt : ‖z‖ < R_t := by simpa [mem_ball, dist_eq_norm] using hz
      calc |(φ + z * Δφ).im| = |φ.im + (z * Δφ).im| := by simp
        _ ≤ |φ.im| + |(z * Δφ).im| := abs_add_le _ _
        _ ≤ |φ.im| + ‖z * Δφ‖ := by gcongr; exact Complex.abs_im_le_norm _
        _ = |φ.im| + ‖z‖ * ‖Δφ‖ := by rw [norm_mul]
        _ ≤ |φ.im| + R_t * ‖Δφ‖ := by gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (F.maj_bound n j (s + z * Δs) (ball_subset_ball hrR.le (hs_line z hz)) c hc_big) ?_
      (norm_nonneg _) (F.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + z * Δφ))).re =
        -2 * (j : ℝ) * (φ + z * Δφ).im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]
    apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * (φ + z * Δφ).im ≤ |-2 * (j : ℝ) * (φ + z * Δφ).im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |(φ + z * Δφ).im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * δ_line := by gcongr
  have hdiff_n : ∀ n : ℤ, DifferentiableOn ℂ (fun z : ℂ =>
      ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        F.coeff n j (s + z * Δs) c *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + z * Δφ)))) (ball 0 R_t) := by
    intro n
    refine DifferentiableOn.fun_sum fun j _ => DifferentiableOn.mul ?_ ?_
    · exact (F.holo_s n j c hc_big).comp
        ((differentiableOn_const s).add (differentiableOn_id.mul (differentiableOn_const Δs)))
        fun z hz => ball_subset_ball hrR.le (hs_line z hz)
    · exact Differentiable.differentiableOn <|
        Complex.differentiable_exp.comp ((differentiable_const _).mul
          ((differentiable_const _).add ((differentiable_const _).mul
            ((differentiable_const φ).add (differentiable_id.mul (differentiable_const Δφ))))))
  have hd := WPoly.hasDerivAt_tsum_int isOpen_ball hM hdiff_n hbd ht
  refine hd.congr_deriv ?_
  -- Termwise derivative equals Δφ * dPhi + Δs * dS!
  have hsum_phi : Summable (fun n : ℤ => Δφ * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.dPhi.coeff n j (s + t * Δs) c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + t * Δφ)))) := by
    refine Summable.mul_left _ ?_
    refine Summable.of_norm_bounded (F.dPhi.summable_maj_sum.mul_left (Real.exp (2 * (J : ℝ) * δ_line))) fun n => ?_
    have hφ_im : |(φ + t * Δφ).im| ≤ δ_line := by
      have ht_lt : ‖t‖ < R_t := by simpa [mem_ball, dist_eq_norm] using ht
      calc |(φ + t * Δφ).im| = |φ.im + (t * Δφ).im| := by simp
        _ ≤ |φ.im| + |(t * Δφ).im| := abs_add_le _ _
        _ ≤ |φ.im| + ‖t * Δφ‖ := by gcongr; exact Complex.abs_im_le_norm _
        _ = |φ.im| + ‖t‖ * ‖Δφ‖ := by rw [norm_mul]
        _ ≤ |φ.im| + R_t * ‖Δφ‖ := by gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul (F.dPhi.maj_bound n j _ (ball_subset_ball hrR.le (hs_line t ht)) c hc_big) ?_
      (norm_nonneg _) (F.dPhi.maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + t * Δφ))).re =
        -2 * (j : ℝ) * (φ + t * Δφ).im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]; apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * (φ + t * Δφ).im ≤ |-2 * (j : ℝ) * (φ + t * Δφ).im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |(φ + t * Δφ).im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * δ_line := by gcongr
  have hsum_s : Summable (fun n : ℤ => Δs * ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      (F.dS hR hrR).coeff n j (s + t * Δs) c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + t * Δφ)))) := by
    refine Summable.mul_left _ ?_
    refine Summable.of_norm_bounded ((F.dS hR hrR).summable_maj_sum.mul_left (Real.exp (2 * (J : ℝ) * δ_line))) fun n => ?_
    have hφ_im : |(φ + t * Δφ).im| ≤ δ_line := by
      have ht_lt : ‖t‖ < R_t := by simpa [mem_ball, dist_eq_norm] using ht
      calc |(φ + t * Δφ).im| = |φ.im + (t * Δφ).im| := by simp
        _ ≤ |φ.im| + |(t * Δφ).im| := abs_add_le _ _
        _ ≤ |φ.im| + ‖t * Δφ‖ := by gcongr; exact Complex.abs_im_le_norm _
        _ = |φ.im| + ‖t‖ * ‖Δφ‖ := by rw [norm_mul]
        _ ≤ |φ.im| + R_t * ‖Δφ‖ := by gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul, mul_comm (Real.exp _)]
    refine mul_le_mul ((F.dS hR hrR).maj_bound n j _ (hs_line t ht) c hc) ?_
      (norm_nonneg _) ((F.dS hR hrR).maj_nonneg n j)
    rw [Complex.norm_exp]
    have him : (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + t * Δφ))).re =
        -2 * (j : ℝ) * (φ + t * Δφ).im := by
      simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [him]; apply Real.exp_le_exp.mpr
    have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
      rw [Finset.mem_Icc] at hj; exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    calc -2 * (j : ℝ) * (φ + t * Δφ).im ≤ |-2 * (j : ℝ) * (φ + t * Δφ).im| := le_abs_self _
      _ = 2 * |(j : ℝ)| * |(φ + t * Δφ).im| := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ 2 * (J : ℝ) * δ_line := by gcongr
  unfold WPoly.eval
  rw [← tsum_mul_left, ← tsum_mul_left, ← hsum_phi.tsum_add hsum_s]
  congr 1; ext n
  have hdt : HasDerivAt (fun z : ℂ => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
      F.coeff n j (s + z * Δs) c *
        Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + z * Δφ))))
      (∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
        (Δφ * (2 * Complex.I * (j : ℂ) * F.coeff n j (s + t * Δs) c) +
          Δs * deriv (fun w => F.coeff n j w c) (s + t * Δs)) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + t * Δφ)))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    have hs_at : HasDerivAt (fun z : ℂ => s + z * Δs) Δs t := by
      simpa using ((hasDerivAt_id t).mul_const Δs).const_add s
    have hcoeff_d : HasDerivAt (fun z : ℂ => F.coeff n j (s + z * Δs) c)
        (deriv (fun w => F.coeff n j w c) (s + t * Δs) * Δs) t := by
      simpa [Function.comp_def] using
        ((((F.holo_s n j c hc_big _ (ball_subset_ball hrR.le (hs_line t ht))).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball hrR.le (hs_line t ht)))).hasDerivAt).comp t hs_at)
    have hlin_φ : HasDerivAt (fun z : ℂ => 2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ + z * Δφ)))
        (2 * Complex.I * (j : ℂ) * Δφ) t := by
      have h1 : HasDerivAt (fun z : ℂ => φ + z * Δφ) Δφ t := by
        simpa using ((hasDerivAt_id t).mul_const Δφ).const_add φ
      convert ((h1.const_mul (j : ℂ)).const_add ((n : ℂ) * (θ : ℂ))).const_mul (2 * Complex.I) using 1
      ring
    convert hcoeff_d.mul hlin_φ.cexp using 1
    ring
  rw [hdt.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold WPoly.dPhi WPoly.dS; dsimp only; ring

/-- `k`-th `t`-derivative of `t ↦ F.eval θ (φ + t Δφ) (s + t Δs) c` at `t = 0`:
equals `∑_{a=0}^k (k choose a) * (iterDPhi a (iterDS step (k - a) F)).eval θ φ s c * Δφ^a * Δs^{k - a}`! -/
lemma iteratedDeriv_eval_line {rad : ℝ} {J : ℕ} (step : ℝ) (hstep : 0 < step)
    (k : ℕ) (hk : (k : ℝ) * step < rad) (F : WPoly s₀ c₀ rad J)
    (θ : ℝ) (φ s c Δφ Δs : ℂ) {R_t : ℝ} (hRt : 0 < R_t)
    (hc : c ∈ ball (c₀ : ℂ) (rad - (k : ℝ) * step))
    (hs_line : ∀ t ∈ ball (0 : ℂ) R_t, s + t * Δs ∈ ball (s₀ : ℂ) (rad - (k : ℝ) * step)) :
    ∀ t ∈ ball (0 : ℂ) R_t,
      iteratedDeriv k (fun z : ℂ => F.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c) t =
        ∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) *
          (iterDPhi a (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c *
          Δφ ^ a * Δs ^ (k - a) := by
  induction k generalizing F with
  | zero =>
    intro t _
    simp [iteratedDeriv_zero, iterDPhi, iterDS, WPoly.eval_shrink]
  | succ k ih =>
    intro t ht
    have hk' : (k : ℝ) * step < rad := by
      have : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by push_cast; ring
      linarith
    have hsub_r : rad - ((k + 1 : ℕ) : ℝ) * step ≤ rad - (k : ℝ) * step := by
      have : ((k + 1 : ℕ) : ℝ) * step = (k : ℝ) * step + step := by push_cast; ring
      linarith
    have hc' : c ∈ ball (c₀ : ℂ) (rad - (k : ℝ) * step) := ball_subset_ball hsub_r hc
    have hs_line' : ∀ z ∈ ball (0 : ℂ) R_t, s + z * Δs ∈ ball (s₀ : ℂ) (rad - (k : ℝ) * step) :=
      fun z hz => ball_subset_ball hsub_r (hs_line z hz)
    have hnhds : ball (0 : ℂ) R_t ∈ nhds t := isOpen_ball.mem_nhds ht
    have hev : iteratedDeriv k (fun z : ℂ => F.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c) =ᶠ[nhds t]
        fun z => ∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) *
          (iterDPhi a (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c *
          Δφ ^ a * Δs ^ (k - a) := by
      filter_upwards [hnhds] with z hz
      exact ih hk' F hc' hs_line' z hz
    -- Differentiate each summand in the Finset.range (k + 1) sum!
    have hsum_d : HasDerivAt
        (fun z => ∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) *
          (iterDPhi a (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c *
          Δφ ^ a * Δs ^ (k - a))
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) *
          (Δφ * (iterDPhi (a + 1) (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c +
           Δs * (iterDPhi a (iterDS step hstep (k + 1 - a) (by
            have hle : ((k + 1 - a : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c) *
          Δφ ^ a * Δs ^ (k - a)) t := by
      refine HasDerivAt.fun_sum fun a ha => ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      let b := k - a
      have hb_eq : k + 1 - a = b + 1 := by omega
      have hb_lt : (b : ℝ) * step < rad := by
        have : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
        nlinarith
      have hb1_lt : ((b + 1 : ℕ) : ℝ) * step < rad := by
        have : ((b + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ k + 1)
        nlinarith
      have hR_b : 0 < rad - (b : ℝ) * step := sub_pos.mpr hb_lt
      have hrR_b : rad - ((b + 1 : ℕ) : ℝ) * step < rad - (b : ℝ) * step := by
        have : ((b + 1 : ℕ) : ℝ) * step = (b : ℝ) * step + step := by push_cast; ring
        linarith
      have hsub_b : rad - ((k + 1 : ℕ) : ℝ) * step ≤ rad - ((b + 1 : ℕ) : ℝ) * step := by
        have : ((b + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ k + 1)
        nlinarith
      let G := iterDPhi a (iterDS step hstep b hb_lt F)
      have hdG := hasDerivAt_eval_line G hR_b hrR_b θ φ s c Δφ Δs hRt
        (ball_subset_ball hsub_b hc) (fun z hz => ball_subset_ball hsub_b (hs_line z hz)) t ht
      have hcomm : (G.dS hR_b hrR_b).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c =
          (iterDPhi a (iterDS step hstep (k + 1 - a) (by
            have hle : ((k + 1 - a : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c := by
        dsimp only [G]
        rw [iterDPhi_dS_eval_eq]
        exact iterDS_eval_congr step hstep hb_eq.symm hb1_lt _ a F _ _ _ _
      have hdG' : HasDerivAt (fun z : ℂ => G.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c)
          (Δφ * (iterDPhi (a + 1) (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c +
           Δs * (iterDPhi a (iterDS step hstep (k + 1 - a) (by
            have hle : ((k + 1 - a : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c) t := by
        refine hdG.congr_deriv ?_
        rw [hcomm]; rfl
      exact ((hdG'.const_mul (k.choose a : ℂ)).mul_const (Δφ ^ a)).mul_const (Δs ^ (k - a))
    rw [iteratedDeriv_succ, (hsum_d.congr_of_eventuallyEq hev).deriv]
    -- Split the sum into the Δφ-shifted part and the Δs-part, then combine via Pascal's identity!
    let T : ℕ → ℂ := fun a =>
      if h : a ≤ k + 1 then
        (iterDPhi a (iterDS step hstep (k + 1 - a) (by
          have hle : ((k + 1 - a : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) a
          nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c * Δφ ^ a * Δs ^ (k + 1 - a)
      else 0
    have hsplit : (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) *
          (Δφ * (iterDPhi (a + 1) (iterDS step hstep (k - a) (by
            have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c +
           Δs * (iterDPhi a (iterDS step hstep (k + 1 - a) (by
            have hle : ((k + 1 - a : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) a
            nlinarith) F)).eval (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c) *
          Δφ ^ a * Δs ^ (k - a)) =
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) * T (a + 1)) +
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) * T a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ha1_le : a + 1 ≤ k + 1 := by omega
      have ha_le1 : a ≤ k + 1 := by omega
      have hsub1 : k + 1 - (a + 1) = k - a := by omega
      have hsub2 : k + 1 - a = (k - a) + 1 := by omega
      dsimp only [T]
      simp only [ha1_le, ha_le1, ↓reduceDIte]
      have hiter1 := iterDS_eval_congr step hstep hsub1 (by
        have hle : ((k + 1 - (a + 1) : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (k + 1) (a + 1)
        nlinarith) (by
        have hle : ((k - a : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
        nlinarith) (a + 1) F (θ : ℂ) (φ + t * Δφ) (s + t * Δs) c
      have hpow_s : Δs ^ (k + 1 - a) = Δs ^ (k - a) * Δs := by rw [hsub2, pow_succ]
      rw [hiter1, hsub1, pow_succ Δφ a, hpow_s]
      ring
    rw [hsplit]
    -- Pascal summation: ∑_{a=0}^k (k choose a) T(a+1) + ∑_{a=0}^k (k choose a) T(a) = ∑_{a=0}^{k+1} ((k+1) choose a) T(a)!
    have hpascal : (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) * T (a + 1)) +
        (∑ a ∈ Finset.range (k + 1), (k.choose a : ℂ) * T a) =
        ∑ a ∈ Finset.range (k + 2), ((k + 1).choose a : ℂ) * T a := by
      rw [Finset.sum_range_succ' (fun a => ((k + 1).choose a : ℂ) * T a) (k + 1)]
      rw [Finset.sum_range_succ' (fun a => (k.choose a : ℂ) * T a) k]
      rw [Finset.sum_range_succ (fun a => (k.choose a : ℂ) * T (a + 1)) k]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul]
      have hmid : (∑ a ∈ Finset.range k, (k.choose a : ℂ) * T (a + 1)) +
          (∑ a ∈ Finset.range k, (k.choose (a + 1) : ℂ) * T (a + 1)) =
          ∑ a ∈ Finset.range k, ((k + 1).choose (a + 1) : ℂ) * T (a + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [Finset.sum_range_succ (fun a => ((k + 1).choose (a + 1) : ℂ) * T (a + 1)) k]
      simp only [Nat.choose_self, Nat.cast_one, one_mul]
      linear_combination hmid
    rw [hpascal]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    dsimp only [T]
    simp only [ha_le, ↓reduceDIte]
    ring

end WPolyTaylor

/-! ### 3. Graded `z`-series algebra (`ZSeries`) for degree-`≤ 6` formal averaging -/

section ZSeriesAlg

variable {s₀ c₀ rad : ℝ}

/-- A graded sequence of `WPoly`s where the `k`-th coefficient has `φ`-degree `J = k`. -/
abbrev ZSeries (s₀ c₀ rad : ℝ) := ∀ k : ℕ, WPoly s₀ c₀ rad k

/-- Finite sum `∑_{i=0}^{n-1} f i` of `WPoly`s of the same degree `J`. -/
noncomputable def wpolySumRange {J : ℕ} : (n : ℕ) → (ℕ → WPoly s₀ c₀ rad J) → WPoly s₀ c₀ rad J
  | 0, _ => WPoly.zero s₀ c₀ rad J
  | n + 1, f => (wpolySumRange n f).add (f n)

lemma eval_wpolySumRange {J : ℕ} (n : ℕ) (f : ℕ → WPoly s₀ c₀ rad J)
    (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    (wpolySumRange n f).eval (θ : ℂ) φ s c = ∑ i ∈ Finset.range n, (f i).eval (θ : ℂ) φ s c := by
  induction n with
  | zero => simp [wpolySumRange, WPoly.eval_zero]
  | succ n ih =>
    rw [wpolySumRange, WPoly.eval_add _ _ θ hs hc, ih, Finset.sum_range_succ]

private lemma wnorm_zero_eq {J : ℕ} : (WPoly.zero s₀ c₀ rad J).wnorm = 0 := by
  simp [WPoly.wnorm, WPoly.zero]

lemma wnorm_wpolySumRange_le {J : ℕ} (n : ℕ) (f : ℕ → WPoly s₀ c₀ rad J) :
    (wpolySumRange n f).wnorm ≤ ∑ i ∈ Finset.range n, (f i).wnorm := by
  induction n with
  | zero => simp [wpolySumRange, wnorm_zero_eq]
  | succ n ih =>
    rw [wpolySumRange, Finset.sum_range_succ]
    exact (WPoly.wnorm_add_le _ _).trans (by linarith)

/-- Cast `WPoly s₀ c₀ rad J₁` along `J₁ = J₂`. -/
noncomputable def wpolyCast {J₁ J₂ : ℕ} (h : J₁ = J₂) (F : WPoly s₀ c₀ rad J₁) :
    WPoly s₀ c₀ rad J₂ :=
  h ▸ F

lemma eval_wpolyCast {J₁ J₂ : ℕ} (h : J₁ = J₂) (F : WPoly s₀ c₀ rad J₁) (θ φ s c : ℂ) :
    (wpolyCast h F).eval θ φ s c = F.eval θ φ s c := by
  subst h; rfl

lemma wnorm_wpolyCast {J₁ J₂ : ℕ} (h : J₁ = J₂) (F : WPoly s₀ c₀ rad J₁) :
    (wpolyCast h F).wnorm = F.wnorm := by
  subst h; rfl

/-- Constant `1` `WPoly` (`J = 0`). -/
noncomputable def wpolyOne (s₀ c₀ rad : ℝ) : WPoly s₀ c₀ rad 0 :=
  WPoly.ofHolo0 s₀ c₀ rad (fun _ _ => 1) 1 zero_le_one
    (fun _ _ => differentiableOn_const 1) (fun _ _ => differentiableOn_const 1)
    (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)

lemma eval_wpolyOne (θ φ s c : ℂ) : (wpolyOne s₀ c₀ rad).eval θ φ s c = 1 :=
  WPoly.eval_ofHolo0 _ _ _ _ _ _ _ _ _ _ θ φ s c

lemma wnorm_wpolyOne_le : (wpolyOne s₀ c₀ rad).wnorm ≤ 1 :=
  WPoly.wnorm_ofHolo0_le _ _ _ _ _ _ _ _ _ _

/-- Graded Cauchy product of two `ZSeries`: `(zMul P Q) q = ∑_{k=0}^q (P k) * (Q (q - k))`! -/
noncomputable def zMul (P Q : ZSeries s₀ c₀ rad) : ZSeries s₀ c₀ rad :=
  fun q => wpolySumRange (q + 1) fun k =>
    if hk : k ≤ q then
      wpolyCast (by omega : k + (q - k) = q) ((P k).mul (Q (q - k)))
    else
      WPoly.zero s₀ c₀ rad q

/-- Constant `1` in `ZSeries`. -/
noncomputable def zOne (s₀ c₀ rad : ℝ) : ZSeries s₀ c₀ rad
  | 0 => wpolyOne s₀ c₀ rad
  | k + 1 => WPoly.zero s₀ c₀ rad (k + 1)

/-- Graded power `P^a` in `ZSeries`. -/
noncomputable def zPow (P : ZSeries s₀ c₀ rad) : ℕ → ZSeries s₀ c₀ rad
  | 0 => zOne s₀ c₀ rad
  | a + 1 => zMul (zPow P a) P

/-- Truncated evaluation `∑_{k=0}^D (P k).eval` at `z = 1`. -/
noncomputable def zEvalPoly (P : ZSeries s₀ c₀ rad) (D : ℕ) (θ φ s c : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (D + 1), (P k).eval θ φ s c

/-- `zEvalPoly` of `zMul P Q`: if `P` vanishes above `D₁` and `Q` vanishes above `D₂`, then
`(zMul P Q).zEvalPoly (D₁ + D₂) = P.zEvalPoly D₁ * Q.zEvalPoly D₂`! -/
lemma zEvalPoly_zMul (P Q : ZSeries s₀ c₀ rad) {D₁ D₂ : ℕ}
    (hP : ∀ k > D₁, ∀ θ φ s c, (P k).eval θ φ s c = 0)
    (hQ : ∀ k > D₂, ∀ θ φ s c, (Q k).eval θ φ s c = 0)
    (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    zEvalPoly (zMul P Q) (D₁ + D₂) (θ : ℂ) φ s c =
      zEvalPoly P D₁ (θ : ℂ) φ s c * zEvalPoly Q D₂ (θ : ℂ) φ s c := by
  unfold zEvalPoly zMul
  have hterm : ∀ q ∈ Finset.range (D₁ + D₂ + 1),
      (wpolySumRange (q + 1) fun k =>
        if hk : k ≤ q then wpolyCast (by omega : k + (q - k) = q) ((P k).mul (Q (q - k)))
        else WPoly.zero s₀ c₀ rad q).eval (θ : ℂ) φ s c =
      ∑ k ∈ Finset.range (q + 1), (P k).eval (θ : ℂ) φ s c * (Q (q - k)).eval (θ : ℂ) φ s c := by
    intro q _
    rw [eval_wpolySumRange (q + 1) _ θ hs hc]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs hc]
  rw [Finset.sum_congr rfl hterm]
  -- Standard finite Cauchy product identity via Finset.sum_mul_sum!
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  -- Both sides are sums of (P a).eval * (Q b).eval over a ≤ D₁, b ≤ D₂!
  have hrhs_eq : (∑ a ∈ Finset.range (D₁ + 1), ∑ b ∈ Finset.range (D₂ + 1),
      (P a).eval (θ : ℂ) φ s c * (Q b).eval (θ : ℂ) φ s c) =
      ∑ q ∈ Finset.range (D₁ + D₂ + 1), ∑ k ∈ Finset.range (q + 1),
        (P k).eval (θ : ℂ) φ s c * (Q (q - k)).eval (θ : ℂ) φ s c := by
    have h1 : (∑ q ∈ Finset.range (D₁ + D₂ + 1), ∑ k ∈ Finset.range (q + 1),
        (P k).eval (θ : ℂ) φ s c * (Q (q - k)).eval (θ : ℂ) φ s c) =
        ∑ p ∈ (Finset.range (D₁ + D₂ + 1) ×ˢ Finset.range (D₁ + D₂ + 1)).filter (fun p => p.1 + p.2 ≤ D₁ + D₂),
          (P p.1).eval (θ : ℂ) φ s c * (Q p.2).eval (θ : ℂ) φ s c := by
      rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => (P x.2).eval (θ : ℂ) φ s c * (Q (x.1 - x.2)).eval (θ : ℂ) φ s c)]
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
      · intro x₁ hx₁ x₂ hx₂ h
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
        have h1 : x₁.2 = x₂.2 := congrArg Prod.fst h
        have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd h
        exact Sigma.ext (by omega) (heq_of_eq h1)
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega
        · ext <;> simp
      · intro _ _; rfl
    rw [h1, ← Finset.sum_product']
    refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp_not => ?_)
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_not
      by_cases h1 : D₁ < p.1
      · rw [hP p.1 h1, zero_mul]
      · have h2 : D₂ < p.2 := by omega
        rw [hQ p.2 h2, mul_zero]
  exact hrhs_eq.symm

lemma zMul_vanish_above (P Q : ZSeries s₀ c₀ rad) {D₁ D₂ : ℕ}
    (hP : ∀ k > D₁, ∀ θ φ s c, (P k).eval θ φ s c = 0)
    (hQ : ∀ k > D₂, ∀ θ φ s c, (Q k).eval θ φ s c = 0) :
    ∀ q > D₁ + D₂, ∀ (θ : ℝ) {φ s c : ℂ}, s ∈ ball (s₀ : ℂ) rad → c ∈ ball (c₀ : ℂ) rad →
      (zMul P Q q).eval (θ : ℂ) φ s c = 0 := by
  intro q hq θ φ s c hs hc
  unfold zMul
  rw [eval_wpolySumRange (q + 1) _ θ hs hc]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [hk', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs hc]
  by_cases h1 : D₁ < k
  · rw [hP k h1, zero_mul]
  · have h2 : D₂ < q - k := by omega
    rw [hQ (q - k) h2, mul_zero]

/-- `wnorm` propagation for `zMul`: if `(P k).wnorm ≤ C_P * η^k` and `(Q k).wnorm ≤ C_Q * η^k`,
then `(zMul P Q q).wnorm ≤ (q + 1) * C_P * C_Q * η^q`! -/
lemma wnorm_zMul_le (P Q : ZSeries s₀ c₀ rad) {η C_P C_Q : ℝ} (hη : 0 ≤ η) (hCP : 0 ≤ C_P) (_hCQ : 0 ≤ C_Q)
    (hP : ∀ k, (P k).wnorm ≤ C_P * η ^ k) (hQ : ∀ k, (Q k).wnorm ≤ C_Q * η ^ k) (q : ℕ) :
    (zMul P Q q).wnorm ≤ ((q + 1 : ℕ) : ℝ) * C_P * C_Q * η ^ q := by
  unfold zMul
  refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
  calc ∑ k ∈ Finset.range (q + 1),
        (if hk : k ≤ q then wpolyCast (by omega : k + (q - k) = q) ((P k).mul (Q (q - k)))
          else WPoly.zero s₀ c₀ rad q).wnorm
      ≤ ∑ _k ∈ Finset.range (q + 1), (C_P * C_Q * η ^ q) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hk', ↓reduceDIte, wnorm_wpolyCast]
        calc ((P k).mul (Q (q - k))).wnorm
            ≤ (P k).wnorm * (Q (q - k)).wnorm := WPoly.wnorm_mul_le _ _
          _ ≤ (C_P * η ^ k) * (C_Q * η ^ (q - k)) :=
              mul_le_mul (hP k) (hQ (q - k)) (Q (q - k)).wnorm_nonneg (by positivity)
          _ = C_P * C_Q * (η ^ k * η ^ (q - k)) := by ring
          _ = C_P * C_Q * η ^ q := by rw [← pow_add, Nat.add_sub_of_le hk']
    _ = ((q + 1 : ℕ) : ℝ) * C_P * C_Q * η ^ q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Exact `zEvalPoly` of `zPow P a`: if `P` vanishes above `D`, then
`(zPow P a).zEvalPoly (a * D) = (P.zEvalPoly D)^a`! -/
lemma zEvalPoly_zPow (P : ZSeries s₀ c₀ rad) {D : ℕ}
    (hP : ∀ k > D, ∀ θ φ s c, (P k).eval θ φ s c = 0)
    (a : ℕ) (θ : ℝ) {φ s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) rad) (hc : c ∈ ball (c₀ : ℂ) rad) :
    (zEvalPoly (zPow P a) (a * D) (θ : ℂ) φ s c = (zEvalPoly P D (θ : ℂ) φ s c) ^ a) ∧
    (∀ k > a * D, (zPow P a k).eval (θ : ℂ) φ s c = 0) := by
  induction a with
  | zero =>
    constructor
    · simp [zPow, zEvalPoly, zOne, eval_wpolyOne]
    · intro k hk
      cases k with
      | zero => omega
      | succ k => simp [zPow, zOne, WPoly.eval_zero]
  | succ a ih =>
    have hmul_eq : (a + 1) * D = a * D + D := by ring
    -- Note: ih.2 holds for fixed (θ, φ, s, c); let's check zEvalPoly_zMul only uses fixed (θ, φ, s, c)!
    -- Actually zEvalPoly_zMul above quantified over ∀ θ φ s c; let's prove it directly for fixed (θ, φ, s, c) or notice hP is ∀!
    constructor
    · rw [hmul_eq, zPow, pow_succ, ← ih.1]
      unfold zEvalPoly zMul
      have hterm : ∀ q ∈ Finset.range (a * D + D + 1),
          (wpolySumRange (q + 1) fun k =>
            if hk : k ≤ q then wpolyCast (by omega : k + (q - k) = q) ((zPow P a k).mul (P (q - k)))
            else WPoly.zero s₀ c₀ rad q).eval (θ : ℂ) φ s c =
          ∑ k ∈ Finset.range (q + 1), (zPow P a k).eval (θ : ℂ) φ s c * (P (q - k)).eval (θ : ℂ) φ s c := by
        intro q _
        rw [eval_wpolySumRange (q + 1) _ θ hs hc]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [hk', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs hc]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      symm
      have h1 : (∑ q ∈ Finset.range (a * D + D + 1), ∑ k ∈ Finset.range (q + 1),
          (zPow P a k).eval (θ : ℂ) φ s c * (P (q - k)).eval (θ : ℂ) φ s c) =
          ∑ p ∈ (Finset.range (a * D + D + 1) ×ˢ Finset.range (a * D + D + 1)).filter (fun p => p.1 + p.2 ≤ a * D + D),
            (zPow P a p.1).eval (θ : ℂ) φ s c * (P p.2).eval (θ : ℂ) φ s c := by
        rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => (zPow P a x.2).eval (θ : ℂ) φ s c * (P (x.1 - x.2)).eval (θ : ℂ) φ s c)]
        refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
          have h1 : x₁.2 = x₂.2 := congrArg Prod.fst h
          have h2 : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd h
          exact Sigma.ext (by omega) (heq_of_eq h1)
        · intro p hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          refine ⟨⟨p.1 + p.2, p.1⟩, by rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega, by ext <;> simp⟩
        · intro _ _; rfl
      rw [h1, ← Finset.sum_product']
      refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp_not => ?_)
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_not
        by_cases h1 : a * D < p.1
        · rw [ih.2 p.1 h1, zero_mul]
        · have h2 : D < p.2 := by omega
          rw [hP p.2 h2, mul_zero]
    · intro k hk
      rw [hmul_eq] at hk
      rw [zPow]; unfold zMul
      rw [eval_wpolySumRange (k + 1) _ θ hs hc]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [hm', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs hc]
      by_cases h1 : a * D < m
      · rw [ih.2 m h1, zero_mul]
      · have h2 : D < k - m := by omega
        rw [hP (k - m) h2, mul_zero]

/-- `wnorm` propagation for `zPow P a`: if `(P k).wnorm ≤ C_P * η^k`, then
`(zPow P a q).wnorm ≤ ((q + 1 : ℕ) : ℝ) ^ a * C_P ^ a * η ^ q`! -/
lemma wnorm_zPow_le (P : ZSeries s₀ c₀ rad) {η C_P : ℝ} (hη : 0 ≤ η) (hCP : 0 ≤ C_P)
    (hP : ∀ k, (P k).wnorm ≤ C_P * η ^ k) (a q : ℕ) :
    (zPow P a q).wnorm ≤ ((q + 1 : ℕ) : ℝ) ^ a * C_P ^ a * η ^ q := by
  induction a generalizing q with
  | zero =>
    cases q with
    | zero =>
      simp only [zPow, zOne, pow_zero, mul_one]
      exact wnorm_wpolyOne_le
    | succ q =>
      simp only [zPow, zOne, wnorm_zero_eq, pow_zero, one_mul]
      exact pow_nonneg hη _
  | succ a ih =>
    rw [zPow]
    unfold zMul
    refine (wnorm_wpolySumRange_le (q + 1) _).trans ?_
    calc ∑ k ∈ Finset.range (q + 1),
          (if hk : k ≤ q then wpolyCast (by omega : k + (q - k) = q) ((zPow P a k).mul (P (q - k)))
            else WPoly.zero s₀ c₀ rad q).wnorm
        ≤ ∑ _k ∈ Finset.range (q + 1), (((q + 1 : ℕ) : ℝ) ^ a * C_P ^ (a + 1) * η ^ q) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [hk', ↓reduceDIte, wnorm_wpolyCast]
          have hkq : ((k + 1 : ℕ) : ℝ) ^ a ≤ ((q + 1 : ℕ) : ℝ) ^ a :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk' 1) a
          calc ((zPow P a k).mul (P (q - k))).wnorm
              ≤ (zPow P a k).wnorm * (P (q - k)).wnorm := WPoly.wnorm_mul_le _ _
            _ ≤ (((k + 1 : ℕ) : ℝ) ^ a * C_P ^ a * η ^ k) * (C_P * η ^ (q - k)) :=
                mul_le_mul (ih k) (hP (q - k)) (P (q - k)).wnorm_nonneg (by positivity)
            _ ≤ (((q + 1 : ℕ) : ℝ) ^ a * C_P ^ a * η ^ k) * (C_P * η ^ (q - k)) := by gcongr
            _ = ((q + 1 : ℕ) : ℝ) ^ a * C_P ^ (a + 1) * (η ^ k * η ^ (q - k)) := by rw [pow_succ]; ring
            _ = ((q + 1 : ℕ) : ℝ) ^ a * C_P ^ (a + 1) * η ^ q := by rw [← pow_add, Nat.add_sub_of_le hk']
      _ = ((q + 1 : ℕ) : ℝ) ^ (a + 1) * C_P ^ (a + 1) * η ^ q := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]; ring

/-- If `P 0 = 0`, then `zPow P a q` only depends on `P 1, ..., P q`! -/
lemma zPow_congr_upto (P₁ P₂ : ZSeries s₀ c₀ rad)
    {M : ℕ} (heq : ∀ k ≤ M, P₁ k = P₂ k) (a : ℕ) :
    ∀ q ≤ M, zPow P₁ a q = zPow P₂ a q := by
  induction a with
  | zero => intro q _; rfl
  | succ a ih =>
    intro q hq
    simp only [zPow, zMul]
    congr 1; ext k
    split_ifs with hk
    · congr 1
      have h1 : zPow P₁ a k = zPow P₂ a k := ih k (hk.trans hq)
      have h2 : P₁ (q - k) = P₂ (q - k) := heq (q - k) (by omega)
      rw [h1, h2]
    · rfl

end ZSeriesAlg

end AttractingTori.Proofs.Order6Averaging

