-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingMain
public import AttractingTori.Proofs.AveragingDefect
public import AttractingTori.Proofs.AveragingRegularity
public import AttractingTori.Proofs.SystemInstantiations
public import AttractingTori.Proofs.CollarGeometry
public import AttractingTori.Proofs.SeriesLimits
public import AttractingTori.Proofs.SeriesLimits6a

@[expose] public section

namespace AttractingTori.Proofs.AveragingBridge

open scoped Real Topology BigOperators ContDiff Complex
open Complex Filter Metric Set
open AttractingTori.Proofs.AveragingCore
open AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.Order6Averaging
open AttractingTori.Proofs.AveragingMain
open AttractingTori.Proofs.AveragingDefect
open AttractingTori.Proofs.AveragingRegularity
open AttractingTori.Proofs.SystemInstantiations
open AttractingTori.Proofs.CollarGeometry
open AttractingTori.Proofs.SeriesLimits
open AttractingTori.Proofs.SeriesLimits6a

/-!
# Averaging Bridge: Joint `C^∞` Regularity, Uniform `C^K` Bounds & Collar ODE Packages

Connects `AveragingMain`, `AveragingDefect`, `AveragingRegularity`, and `SystemInstantiations`
to `CollarGeometry`, producing clean real `C^∞` ODE packages for Systems 1 and 2:

1. **Multivariate Complex-to-Real Polydisc Regularity & Bounds**:
   - `holo2_differentiableAt_prod`: joint `ℂ`-differentiability of separately holomorphic
     bounded functions on a 2D complex polydisc.
   - `continuousOn_of_separately_holo4`: joint continuity of separately holomorphic bounded
     functions on a 4D complex polydisc.
   - `holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le`: 2-variable real `C^∞` + `C^k`
     Cauchy bounds (for `Bphi`, `Bs`).
   - `holo_polydisc4_real_contDiffAt`: 4-variable real `C^∞` regularity (for joint smoothness
     in `(θ, x, s, c)`).

2. **`WPoly` Complex `θ`-Holomorphicity & Holomorphic Composition**:
   - `wpoly_eval_and_evalDTheta_holo4`: complex strip holomorphicity in `θ` and separate
     holomorphicity + uniform bounds in `(θ, φ, s, c)` for `F.eval` and `F.evalDTheta`.
   - `wpoly_eval_comp_holo`: holomorphicity of `z ↦ F.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)`.
   - Separate holomorphicity in `(φ, s, c)` and joint `C^∞` smoothness in `(θ, x, s, c)` of
     `deltaPhi, deltaS, dθDeltaPhi, dφDeltaPhi, dsDeltaPhi, dθDeltaS, dφDeltaS, dsDeltaS,
     detDW, defPhi, defS, remPhi, remS`.

3. **Exact Collar ODE Pushforward**:
   - `sys1_real_collar_ode`: pushes real solutions of the System 1 averaged ODE to exact
     solutions `(φ(θ), r(θ))` of `φ' = 1 / r`, `r' = collarDrift1 θ φ r c` with `0 < r < 1/4`.
   - `sys2_real_collar_ode`: pushes real solutions of the System 2 averaged ODE to exact
     solutions `(φ(θ), r(θ))` of `φ' = 1 / r + r¹¹⁹ / (hbVal r)²`, `r' = collarDrift2 θ φ r c`
     with `0 < r < 1/4`.
-/

/-! ### Part 1: Multivariate Complex-to-Real Polydisc Helpers -/

/-- Helper: 1D complex Taylor remainder bound `‖g(z₀ + h) - g z₀ - deriv g z₀ * h‖ ≤ B * ‖h‖^2`
on `ball z₀ (ρ / 2)` for `g` holomorphic and bounded by `M` on `ball z₀ ρ`. -/
private lemma complex_taylor1_rem_le {g : ℂ → ℂ} {z₀ : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball z₀ ρ)) (hbd : ∀ z ∈ ball z₀ ρ, ‖g z‖ ≤ M)
    {h : ℂ} (hh : ‖h‖ < ρ / 2) :
    ‖g (z₀ + h) - g z₀ - deriv g z₀ * h‖ ≤ (2 * M / (ρ / 2) ^ 2) * ‖h‖ ^ 2 := by
  by_cases hh0 : h = 0
  · subst hh0; simp
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  let B2 : ℝ := 2 * M / (ρ / 2) ^ 2
  have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
  have hcb_sub : closedBall z₀ ‖h‖ ⊆ ball z₀ (ρ / 2) := fun z hz => by
    rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hz) hh
  have hbd2 : ∀ z ∈ ball z₀ (ρ / 2), ‖deriv (deriv g) z‖ ≤ B2 := fun z hz => by
    have h2 := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hρ) hM hg hbd 2 hz
    rw [iteratedDeriv_succ, iteratedDeriv_one, sub_half] at h2
    simpa [Nat.factorial_two, B2] using h2
  let ϕ : ℂ → ℂ := fun z => g z - g z₀ - deriv g z₀ * (z - z₀)
  have hϕ_diff : ∀ z ∈ closedBall z₀ ‖h‖, HasDerivAt ϕ (deriv g z - deriv g z₀) z := fun z hz => by
    have hz_in : z ∈ ball z₀ ρ := ball_subset_ball (half_lt_self hρ).le (hcb_sub hz)
    have hzd : DifferentiableAt ℂ g z := (hg z hz_in).differentiableAt (isOpen_ball.mem_nhds hz_in)
    have hd_lin : HasDerivAt (fun z => deriv g z₀ * (z - z₀)) (deriv g z₀) z := by
      simpa using ((hasDerivAt_id z).sub_const z₀).const_mul (deriv g z₀)
    exact (hzd.hasDerivAt.sub_const _).sub hd_lin
  have hϕ'_bd : ∀ z ∈ closedBall z₀ ‖h‖, ‖deriv g z - deriv g z₀‖ ≤ B2 * ‖h‖ := fun z hz => by
    have hdg : DifferentiableOn ℂ (deriv g) (ball z₀ (ρ / 2)) :=
      (hg.deriv isOpen_ball).mono (ball_subset_ball (half_lt_self hρ).le)
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
      (fun y hy => (hdg y (hcb_sub hy)).differentiableAt (isOpen_ball.mem_nhds (hcb_sub hy)))
      (fun y hy => hbd2 y (hcb_sub hy)) (convex_closedBall z₀ ‖h‖)
      (mem_closedBall_self hh_pos.le) hz
    calc ‖deriv g z - deriv g z₀‖ ≤ B2 * ‖z - z₀‖ := hmvt
      _ ≤ B2 * ‖h‖ := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz) hB2_nn
  have hmvt_ϕ := Convex.norm_image_sub_le_of_norm_deriv_le (f := ϕ)
    (fun z hz => (hϕ_diff z hz).differentiableAt)
    (fun z hz => by rw [(hϕ_diff z hz).deriv]; exact hϕ'_bd z hz)
    (convex_closedBall z₀ ‖h‖) (mem_closedBall_self hh_pos.le)
    (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]))
  have hϕ_rew : ϕ (z₀ + h) - ϕ z₀ = g (z₀ + h) - g z₀ - deriv g z₀ * h := by dsimp only [ϕ]; ring
  rw [hϕ_rew, add_sub_cancel_left] at hmvt_ϕ
  calc ‖g (z₀ + h) - g z₀ - deriv g z₀ * h‖ ≤ B2 * ‖h‖ * ‖h‖ := hmvt_ϕ
    _ = B2 * ‖h‖ ^ 2 := by ring

/-- Joint `ℂ`-differentiability of any separately holomorphic uniformly bounded function
`g : ℂ → ℂ → ℂ` on `ball z₁ r₁ ×ˢ ball z₂ r₂`. -/
lemma holo2_differentiableAt_prod {g : ℂ → ℂ → ℂ} {z₁ z₂ : ℂ} {r₁ r₂ M : ℝ}
    (hM : 0 ≤ M)
    (hg₁ : ∀ w₂ ∈ ball z₂ r₂, DifferentiableOn ℂ (fun w₁ => g w₁ w₂) (ball z₁ r₁))
    (hg₂ : ∀ w₁ ∈ ball z₁ r₁, DifferentiableOn ℂ (fun w₂ => g w₁ w₂) (ball z₂ r₂))
    (hbd : ∀ w₁ ∈ ball z₁ r₁, ∀ w₂ ∈ ball z₂ r₂, ‖g w₁ w₂‖ ≤ M)
    {a₁ a₂ : ℂ} (ha₁ : a₁ ∈ ball z₁ r₁) (ha₂ : a₂ ∈ ball z₂ r₂) :
    DifferentiableAt ℂ (fun p : ℂ × ℂ => g p.1 p.2) (a₁, a₂) := by
  set ρ₁ : ℝ := (r₁ - dist a₁ z₁) / 2
  set ρ₂ : ℝ := (r₂ - dist a₂ z₂) / 2
  have hρ₁ : 0 < ρ₁ := half_pos (sub_pos.mpr (mem_ball.mp ha₁))
  have hρ₂ : 0 < ρ₂ := half_pos (sub_pos.mpr (mem_ball.mp ha₂))
  set ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hsub₁ : ball a₁ ρ ⊆ ball z₁ r₁ := fun w hw => by
    rw [mem_ball] at hw ⊢
    have h1 : ρ ≤ ρ₁ := min_le_left _ _
    have hρ₁_def : ρ₁ = (r₁ - dist a₁ z₁) / 2 := rfl
    linarith [dist_triangle w a₁ z₁]
  have hsub₂ : ball a₂ ρ ⊆ ball z₂ r₂ := fun w hw => by
    rw [mem_ball] at hw ⊢
    have h2 : ρ ≤ ρ₂ := min_le_right _ _
    have hρ₂_def : ρ₂ = (r₂ - dist a₂ z₂) / 2 := rfl
    linarith [dist_triangle w a₂ z₂]
  let d₁ : ℂ := deriv (fun w₁ => g w₁ a₂) a₁
  let d₂ : ℂ := deriv (fun w₂ => g a₁ w₂) a₂
  let L : ℂ × ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d₁).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d₂).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  -- Show HasFDerivAt with derivative L via quadratic error bound on ball 0 (ρ/2)
  refine HasFDerivAt.differentiableAt (f' := L) ?_
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hholo_d1 : DifferentiableOn ℂ (fun w₂ => deriv (fun w₁ => g w₁ w₂) a₁) (ball a₂ ρ) :=
    holo_deriv_param_of_separately_holo hM
      (fun w₁ hw₁ => (hg₂ w₁ (hsub₁ hw₁)).mono hsub₂)
      (fun w₂ hw₂ => (hg₁ w₂ (hsub₂ hw₂)).mono hsub₁)
      (fun w₂ hw₂ w₁ hw₁ => hbd w₁ (hsub₁ hw₁) w₂ (hsub₂ hw₂))
      (mem_ball_self hρ)
  have hd1_bd : ∀ w₂ ∈ ball a₂ ρ, ‖deriv (fun w₁ => g w₁ w₂) a₁‖ ≤ M / (ρ / 2) := fun w₂ hw₂ => by
    have h := norm_deriv_le_of_holo_ball hρ (half_lt_self hρ) hM
      ((hg₁ w₂ (hsub₂ hw₂)).mono hsub₁) (fun w₁ hw₁ => hbd w₁ (hsub₁ hw₁) w₂ (hsub₂ hw₂))
      (mem_ball_self (half_pos hρ))
    rwa [sub_half] at h
  have hd1_lip : ∀ h₂ : ℂ, ‖h₂‖ < ρ / 2 →
      ‖deriv (fun w₁ => g w₁ (a₂ + h₂)) a₁ - d₁‖ ≤ (M / (ρ / 2) ^ 2) * ‖h₂‖ := fun h₂ hh₂ => by
    have hcb : closedBall a₂ ‖h₂‖ ⊆ ball a₂ (ρ / 2) := fun z hz => by
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hz) hh₂
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun w₂ => deriv (fun w₁ => g w₁ w₂) a₁)
      (fun z hz => (hholo_d1 z (ball_subset_ball (half_lt_self hρ).le (hcb hz))).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hρ).le (hcb hz))))
      (fun z hz => by
        have h := norm_deriv_le_of_holo_ball hρ (half_lt_self hρ) (by positivity) hholo_d1 hd1_bd (hcb hz)
        rw [sub_half, div_div, ← sq] at h; exact h)
      (convex_closedBall a₂ ‖h₂‖) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]))
    simpa [d₁] using hmvt
  -- Combine the 3 quadratic pieces!
  let B : ℝ := 5 * M / (ρ / 2) ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ × ℂ) (lt_min (half_pos hρ) (div_pos hε (by positivity : 0 < B + 1)))] with h hh
  have hh_norm : ‖h‖ < min (ρ / 2) (ε / (B + 1)) := by simpa [mem_ball, dist_zero_right] using hh
  have hh_lt_ρ : ‖h‖ < ρ / 2 := lt_of_lt_of_le hh_norm (min_le_left _ _)
  have hh_lt_ε : ‖h‖ < ε / (B + 1) := lt_of_lt_of_le hh_norm (min_le_right _ _)
  have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have hh2_le : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have hh1_lt : ‖h.1‖ < ρ / 2 := lt_of_le_of_lt hh1_le hh_lt_ρ
  have hh2_lt : ‖h.2‖ < ρ / 2 := lt_of_le_of_lt hh2_le hh_lt_ρ
  have ha2h2 : a₂ + h.2 ∈ ball a₂ ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith
  have hL_eval : L h = d₁ * h.1 + d₂ * h.2 := by
    simp [L, mul_comm]
  change ‖g (a₁ + h.1) (a₂ + h.2) - g a₁ a₂ - L h‖ ≤ ε * ‖h‖
  rw [hL_eval]
  have hsplit : g (a₁ + h.1) (a₂ + h.2) - g a₁ a₂ - (d₁ * h.1 + d₂ * h.2) =
      (g (a₁ + h.1) (a₂ + h.2) - g a₁ (a₂ + h.2) - deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ * h.1) +
      ((deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁) * h.1) +
      (g a₁ (a₂ + h.2) - g a₁ a₂ - d₂ * h.2) := by ring
  rw [hsplit]
  have hp1 := complex_taylor1_rem_le hρ hM ((hg₁ _ (hsub₂ ha2h2)).mono hsub₁)
    (fun w₁ hw₁ => hbd w₁ (hsub₁ hw₁) _ (hsub₂ ha2h2)) hh1_lt
  have hp2 : ‖(deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁) * h.1‖ ≤ (M / (ρ / 2) ^ 2) * ‖h‖ ^ 2 := by
    rw [norm_mul]
    calc ‖deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁‖ * ‖h.1‖
        ≤ ((M / (ρ / 2) ^ 2) * ‖h.2‖) * ‖h.1‖ := mul_le_mul_of_nonneg_right (hd1_lip h.2 hh2_lt) (norm_nonneg _)
      _ ≤ ((M / (ρ / 2) ^ 2) * ‖h‖) * ‖h‖ := by gcongr
      _ = (M / (ρ / 2) ^ 2) * ‖h‖ ^ 2 := by ring
  have hp3 := complex_taylor1_rem_le hρ hM ((hg₂ a₁ ha₁).mono hsub₂)
    (fun w₂ hw₂ => hbd a₁ ha₁ w₂ (hsub₂ hw₂)) hh2_lt
  have hsq1 : ‖h.1‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh1_le 2
  have hsq2 : ‖h.2‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh2_le 2
  have htri1 := norm_add_le
    ((g (a₁ + h.1) (a₂ + h.2) - g a₁ (a₂ + h.2) - deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ * h.1) +
      (deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁) * h.1)
    (g a₁ (a₂ + h.2) - g a₁ a₂ - d₂ * h.2)
  have htri2 := norm_add_le
    (g (a₁ + h.1) (a₂ + h.2) - g a₁ (a₂ + h.2) - deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ * h.1)
    ((deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁) * h.1)
  have hquad : ‖(g (a₁ + h.1) (a₂ + h.2) - g a₁ (a₂ + h.2) - deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ * h.1) +
      (deriv (fun w₁ => g w₁ (a₂ + h.2)) a₁ - d₁) * h.1 +
      (g a₁ (a₂ + h.2) - g a₁ a₂ - d₂ * h.2)‖ ≤ B * ‖h‖ ^ 2 := by
    have hcoeff : 2 * M / (ρ / 2) ^ 2 * ‖h.1‖ ^ 2 + M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 +
        2 * M / (ρ / 2) ^ 2 * ‖h.2‖ ^ 2 ≤ B * ‖h‖ ^ 2 := by
      have : 2 * M / (ρ / 2) ^ 2 * ‖h.1‖ ^ 2 ≤ 2 * M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq1 (by positivity)
      have : 2 * M / (ρ / 2) ^ 2 * ‖h.2‖ ^ 2 ≤ 2 * M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq2 (by positivity)
      have hsum5 : 2 * M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 + M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 +
          2 * M / (ρ / 2) ^ 2 * ‖h‖ ^ 2 = B * ‖h‖ ^ 2 := by dsimp only [B]; ring
      linarith
    dsimp only [d₂] at *
    linarith
  have hB_lt : B * ‖h‖ ≤ ε := by
    have h1 : (B + 1) * ‖h‖ ≤ ε := by
      have := (lt_div_iff₀ (by positivity : 0 < B + 1)).mp hh_lt_ε
      linarith
    nlinarith [norm_nonneg h]
  calc ‖_‖ ≤ B * ‖h‖ ^ 2 := hquad
    _ = (B * ‖h‖) * ‖h‖ := by ring
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hB_lt (norm_nonneg _)

/-- Joint continuity at the center of a 4D complex polydisc for any separately holomorphic
uniformly bounded function `f : ℂ → ℂ → ℂ → ℂ → ℂ`. -/
lemma continuousAt_of_separately_holo4 {f : ℂ → ℂ → ℂ → ℂ → ℂ} {z₀ z₁ z₂ z₃ : ℂ} {r₀ r₁ r₂ r₃ M : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hM : 0 ≤ M)
    (hf₀ : ∀ w₁ ∈ ball z₁ r₁, ∀ w₂ ∈ ball z₂ r₂, ∀ w₃ ∈ ball z₃ r₃,
      DifferentiableOn ℂ (fun w₀ => f w₀ w₁ w₂ w₃) (ball z₀ r₀))
    (hf₁ : ∀ w₀ ∈ ball z₀ r₀, ∀ w₂ ∈ ball z₂ r₂, ∀ w₃ ∈ ball z₃ r₃,
      DifferentiableOn ℂ (fun w₁ => f w₀ w₁ w₂ w₃) (ball z₁ r₁))
    (hf₂ : ∀ w₀ ∈ ball z₀ r₀, ∀ w₁ ∈ ball z₁ r₁, ∀ w₃ ∈ ball z₃ r₃,
      DifferentiableOn ℂ (fun w₂ => f w₀ w₁ w₂ w₃) (ball z₂ r₂))
    (hf₃ : ∀ w₀ ∈ ball z₀ r₀, ∀ w₁ ∈ ball z₁ r₁, ∀ w₂ ∈ ball z₂ r₂,
      DifferentiableOn ℂ (fun w₃ => f w₀ w₁ w₂ w₃) (ball z₃ r₃))
    (hbd : ∀ w₀ ∈ ball z₀ r₀, ∀ w₁ ∈ ball z₁ r₁, ∀ w₂ ∈ ball z₂ r₂, ∀ w₃ ∈ ball z₃ r₃,
      ‖f w₀ w₁ w₂ w₃‖ ≤ M) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ => f p.1 p.2.1 p.2.2.1 p.2.2.2) (z₀, z₁, z₂, z₃) := by
  -- 1D Lipschitz bound on each half-ball!
  have hlip1D : ∀ {g : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r → DifferentiableOn ℂ g (ball a r) →
      (∀ w ∈ ball a r, ‖g w‖ ≤ M) → ∀ w ∈ ball a (r / 2), ‖g w - g a‖ ≤ (M / (r / 2)) * ‖w - a‖ := by
    intro g a r hr hg hgb w hw
    have hcb : closedBall a ‖w - a‖ ⊆ ball a (r / 2) := fun u hu => by
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hu) (by simpa [mem_ball, dist_eq_norm] using hw)
    exact Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
      (fun u hu => (hg u (ball_subset_ball (half_lt_self hr).le (hcb hu))).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hr).le (hcb hu))))
      (fun u hu => by
        have h := norm_deriv_le_of_holo_ball hr (half_lt_self hr) hM hg hgb (hcb hu)
        rwa [sub_half] at h)
      (convex_closedBall a ‖w - a‖) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (by rw [dist_eq_norm]))
  rw [Metric.continuousAt_iff]
  intro ε hε
  set L : ℝ := M / (r₀ / 2) + M / (r₁ / 2) + M / (r₂ / 2) + M / (r₃ / 2) + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  set δ : ℝ := min (min (r₀ / 2) (r₁ / 2)) (min (min (r₂ / 2) (r₃ / 2)) (ε / L))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, fun p hp => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hp
  rcases hp with ⟨hp0', hp_rest⟩
  rw [Prod.dist_eq, max_lt_iff] at hp_rest
  rcases hp_rest with ⟨hp1', hp_rest2⟩
  rw [Prod.dist_eq, max_lt_iff] at hp_rest2
  rcases hp_rest2 with ⟨hp2', hp3'⟩
  have hp0 : ‖p.1 - z₀‖ < δ := by rwa [dist_eq_norm] at hp0'
  have hp1 : ‖p.2.1 - z₁‖ < δ := by rwa [dist_eq_norm] at hp1'
  have hp2 : ‖p.2.2.1 - z₂‖ < δ := by rwa [dist_eq_norm] at hp2'
  have hp3 : ‖p.2.2.2 - z₃‖ < δ := by rwa [dist_eq_norm] at hp3'
  have hm0 : p.1 ∈ ball z₀ (r₀ / 2) := by
    rw [mem_ball, dist_eq_norm]; exact hp0.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hm1 : p.2.1 ∈ ball z₁ (r₁ / 2) := by
    rw [mem_ball, dist_eq_norm]; exact hp1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hm2 : p.2.2.1 ∈ ball z₂ (r₂ / 2) := by
    rw [mem_ball, dist_eq_norm]; exact hp2.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hm3 : p.2.2.2 ∈ ball z₃ (r₃ / 2) := by
    rw [mem_ball, dist_eq_norm]; exact hp3.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_ε : δ ≤ ε / L := (min_le_right _ _).trans (min_le_right _ _)
  have hm0' := ball_subset_ball (half_lt_self hr₀).le hm0
  have hm1' := ball_subset_ball (half_lt_self hr₁).le hm1
  have hm2' := ball_subset_ball (half_lt_self hr₂).le hm2
  have hm3' := ball_subset_ball (half_lt_self hr₃).le hm3
  have e0 := hlip1D hr₀ (hf₀ p.2.1 hm1' p.2.2.1 hm2' p.2.2.2 hm3')
    (fun w hw => hbd w hw p.2.1 hm1' p.2.2.1 hm2' p.2.2.2 hm3') p.1 hm0
  have e1 := hlip1D hr₁ (hf₁ z₀ (mem_ball_self hr₀) p.2.2.1 hm2' p.2.2.2 hm3')
    (fun w hw => hbd z₀ (mem_ball_self hr₀) w hw p.2.2.1 hm2' p.2.2.2 hm3') p.2.1 hm1
  have e2 := hlip1D hr₂ (hf₂ z₀ (mem_ball_self hr₀) z₁ (mem_ball_self hr₁) p.2.2.2 hm3')
    (fun w hw => hbd z₀ (mem_ball_self hr₀) z₁ (mem_ball_self hr₁) w hw p.2.2.2 hm3') p.2.2.1 hm2
  have e3 := hlip1D hr₃ (hf₃ z₀ (mem_ball_self hr₀) z₁ (mem_ball_self hr₁) z₂ (mem_ball_self hr₂))
    (fun w hw => hbd z₀ (mem_ball_self hr₀) z₁ (mem_ball_self hr₁) z₂ (mem_ball_self hr₂) w hw) p.2.2.2 hm3
  rw [dist_eq_norm]
  have htel : f p.1 p.2.1 p.2.2.1 p.2.2.2 - f z₀ z₁ z₂ z₃ =
      (f p.1 p.2.1 p.2.2.1 p.2.2.2 - f z₀ p.2.1 p.2.2.1 p.2.2.2) +
      (f z₀ p.2.1 p.2.2.1 p.2.2.2 - f z₀ z₁ p.2.2.1 p.2.2.2) +
      (f z₀ z₁ p.2.2.1 p.2.2.2 - f z₀ z₁ z₂ p.2.2.2) +
      (f z₀ z₁ z₂ p.2.2.2 - f z₀ z₁ z₂ z₃) := by ring
  rw [htel]
  have htri : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    have h1 := norm_add_le (a + b + c) d
    have h2 := norm_add_le (a + b) c
    have h3 := norm_add_le a b
    linarith
  have hsum_le : ‖f p.1 p.2.1 p.2.2.1 p.2.2.2 - f z₀ p.2.1 p.2.2.1 p.2.2.2‖ +
      ‖f z₀ p.2.1 p.2.2.1 p.2.2.2 - f z₀ z₁ p.2.2.1 p.2.2.2‖ +
      ‖f z₀ z₁ p.2.2.1 p.2.2.2 - f z₀ z₁ z₂ p.2.2.2‖ +
      ‖f z₀ z₁ z₂ p.2.2.2 - f z₀ z₁ z₂ z₃‖ < L * δ := by
    have h0' : (M / (r₀ / 2)) * ‖p.1 - z₀‖ ≤ (M / (r₀ / 2)) * δ := mul_le_mul_of_nonneg_left hp0.le (by positivity)
    have h1' : (M / (r₁ / 2)) * ‖p.2.1 - z₁‖ ≤ (M / (r₁ / 2)) * δ := mul_le_mul_of_nonneg_left hp1.le (by positivity)
    have h2' : (M / (r₂ / 2)) * ‖p.2.2.1 - z₂‖ ≤ (M / (r₂ / 2)) * δ := mul_le_mul_of_nonneg_left hp2.le (by positivity)
    have h3' : (M / (r₃ / 2)) * ‖p.2.2.2 - z₃‖ ≤ (M / (r₃ / 2)) * δ := mul_le_mul_of_nonneg_left hp3.le (by positivity)
    have hL_eq : L * δ = (M / (r₀ / 2)) * δ + (M / (r₁ / 2)) * δ + (M / (r₂ / 2)) * δ + (M / (r₃ / 2)) * δ + δ := by
      dsimp only [L]; ring
    linarith
  have hLδ : L * δ ≤ ε := by
    calc L * δ ≤ L * (ε / L) := mul_le_mul_of_nonneg_left hδ_ε hL.le
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hL)
  exact lt_of_le_of_lt (htri _ _ _ _) (lt_of_lt_of_le hsum_le hLδ)

/-- 2-variable complex-to-real `C^∞` smoothness and `iteratedFDeriv` Cauchy bound on a polydisc
(obtained immediately by embedding `Euc 2 →L[ℝ] Euc 3` into the 3-variable theorem!). -/
theorem holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le
    {f : ℂ → ℂ → ℂ} {s₀ c₀ r₁ r₂ M : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hM : 0 ≤ M)
    (hf₁ : ∀ c ∈ ball (c₀ : ℂ) r₂, DifferentiableOn ℂ (fun s => f s c) (ball (s₀ : ℂ) r₁))
    (hf₂ : ∀ s ∈ ball (s₀ : ℂ) r₁, DifferentiableOn ℂ (fun c => f s c) (ball (c₀ : ℂ) r₂))
    (hbd : ∀ s ∈ ball (s₀ : ℂ) r₁, ∀ c ∈ ball (c₀ : ℂ) r₂, ‖f s c‖ ≤ M) :
    let B : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p.ofLp 0 ∈ Ioo (s₀ - r₁ / 2) (s₀ + r₁ / 2) ∧
           p.ofLp 1 ∈ Ioo (c₀ - r₂ / 2) (c₀ + r₂ / 2)}
    let f_real : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => (f (p.ofLp 0) (p.ofLp 1)).re
    ContDiffOn ℝ ⊤ f_real B ∧
    ∀ (k : ℕ), ∀ p ∈ B,
      ‖iteratedFDeriv ℝ k f_real p‖ ≤
        (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / (min (r₁ / 2) (r₂ / 2)) ^ k := by
  intro B f_real
  let f3 : ℂ → ℂ → ℂ → ℂ := fun _ s c => f s c
  let r₀ : ℝ := min r₁ r₂
  have hr₀ : 0 < r₀ := lt_min hr₁ hr₂
  have h3 := holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le (f := f3) (x₀ := 0) (s₀ := s₀)
    (c₀ := c₀) hr₀ hr₁ hr₂ hM
    (fun s _ c _ => differentiableOn_const _)
    (fun _ _ c hc => hf₁ c hc)
    (fun _ _ s hs => hf₂ s hs)
    (fun _ _ s hs c hc => hbd s hs c hc)
  -- Linear isometric embedding ι : Euc 2 →L[ℝ] Euc 3 sending (s, c) ↦ (0, s, c)
  let ι_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun p => WithLp.toLp 2 ![0, p.ofLp 0, p.ofLp 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp }
  let ι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) := ι_lin.toContinuousLinearMap
  have hι_norm : ‖ι‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [ι, ι_lin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    exact le_rfl
  have hι_maps : MapsTo ι B {q : EuclideanSpace ℝ (Fin 3) |
      q.ofLp 0 ∈ Ioo (0 - r₀ / 2) (0 + r₀ / 2) ∧
      q.ofLp 1 ∈ Ioo (s₀ - r₁ / 2) (s₀ + r₁ / 2) ∧
      q.ofLp 2 ∈ Ioo (c₀ - r₂ / 2) (c₀ + r₂ / 2)} := fun p hp => by
    have h0 : (ι p).ofLp 0 = 0 := rfl
    have h1 : (ι p).ofLp 1 = p.ofLp 0 := rfl
    have h2 : (ι p).ofLp 2 = p.ofLp 1 := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; exact ⟨by linarith, by linarith⟩
    · rw [h1]; exact hp.1
    · rw [h2]; exact hp.2
  have hcomp_eq : f_real = (fun q : EuclideanSpace ℝ (Fin 3) => (f3 (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) ∘ ι := by
    ext p; rfl
  have hmin_eq : min (r₀ / 2) (min (r₁ / 2) (r₂ / 2)) = min (r₁ / 2) (r₂ / 2) := by
    dsimp only [r₀]; rw [min_div_div_right (by norm_num : (0 : ℝ) ≤ 2), min_self]
  constructor
  · rw [hcomp_eq]
    exact h3.1.comp ι.contDiff.contDiffOn hι_maps
  · intro k p hp
    let B3 : Set (EuclideanSpace ℝ (Fin 3)) :=
      {q | q.ofLp 0 ∈ Ioo (0 - r₀ / 2) (0 + r₀ / 2) ∧
           q.ofLp 1 ∈ Ioo (s₀ - r₁ / 2) (s₀ + r₁ / 2) ∧
           q.ofLp 2 ∈ Ioo (c₀ - r₂ / 2) (c₀ + r₂ / 2)}
    have hB3_open : IsOpen B3 :=
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
        ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)).inter
          (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)))
    have hpre_open : IsOpen (ι ⁻¹' B3) := hB3_open.preimage ι.continuous
    rw [hcomp_eq, ← iteratedFDerivWithin_of_isOpen k hpre_open (hι_maps hp)]
    rw [ι.iteratedFDerivWithin_comp_right (h3.1.of_le le_top) hB3_open.uniqueDiffOn hpre_open.uniqueDiffOn (hι_maps hp) (le_refl _)]
    rw [iteratedFDerivWithin_of_isOpen k hB3_open (hι_maps hp)]
    have hcomp_le : ‖(iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => (f3 (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) (ι p)).compContinuousLinearMap (fun _ : Fin k => ι)‖ ≤
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => (f3 (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) (ι p)‖ * ∏ _i : Fin k, ‖ι‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    have hprod_le : (∏ _i : Fin k, ‖ι‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_fin]; exact pow_le_one₀ (norm_nonneg _) hι_norm
    calc _ ≤ ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => (f3 (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) (ι p)‖ * 1 :=
          hcomp_le.trans (mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => (f3 (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) (ι p)‖ := mul_one _
      _ ≤ (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / (min (r₀ / 2) (min (r₁ / 2) (r₂ / 2))) ^ k := h3.2 k (ι p) (hι_maps hp)
      _ = (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / (min (r₁ / 2) (r₂ / 2)) ^ k := by rw [hmin_eq]

/-- Coordinate projection `p ↦ (p.ofLp i : ℂ)` on `EuclideanSpace ℝ (Fin 4)`. -/
private noncomputable def coordCLM4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private lemma norm_coordCLM4_le (i : Fin 4) (v : EuclideanSpace ℝ (Fin 4)) :
    ‖coordCLM4 i v‖ ≤ ‖v‖ := by
  simp only [coordCLM4, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  exact PiLp.norm_apply_le v i

/-- 4-variable monomial `k`-linear continuous map with operator norm `≤ 1`. -/
private noncomputable def monoMultilinear4 (k n₀ n₁ n₂ : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin 4)) ℂ :=
  ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ |>.compContinuousLinearMap fun j : Fin k =>
    if (j : ℕ) < n₀ then coordCLM4 0
    else if (j : ℕ) < n₀ + n₁ then coordCLM4 1
    else if (j : ℕ) < n₀ + n₁ + n₂ then coordCLM4 2
    else coordCLM4 3

private lemma monoMultilinear4_norm_le (k n₀ n₁ n₂ : ℕ) :
    ‖monoMultilinear4 k n₀ n₁ n₂‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  unfold monoMultilinear4
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  rw [norm_prod]
  gcongr with i
  split_ifs
  · exact norm_coordCLM4_le 0 (v i)
  · exact norm_coordCLM4_le 1 (v i)
  · exact norm_coordCLM4_le 2 (v i)
  · exact norm_coordCLM4_le 3 (v i)

private lemma monoMultilinear4_diag (k n₀ n₁ n₂ n₃ : ℕ) (hsum : n₀ + n₁ + n₂ + n₃ = k)
    (v : EuclideanSpace ℝ (Fin 4)) :
    monoMultilinear4 k n₀ n₁ n₂ (fun _ => v) =
      ((v.ofLp 0 : ℂ)) ^ n₀ * ((v.ofLp 1 : ℂ)) ^ n₁ * ((v.ofLp 2 : ℂ)) ^ n₂ * ((v.ofLp 3 : ℂ)) ^ n₃ := by
  unfold monoMultilinear4
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  let f : Fin k → ℂ := fun i =>
    if (i : ℕ) < n₀ then (v.ofLp 0 : ℂ)
    else if (i : ℕ) < n₀ + n₁ then (v.ofLp 1 : ℂ)
    else if (i : ℕ) < n₀ + n₁ + n₂ then (v.ofLp 2 : ℂ)
    else (v.ofLp 3 : ℂ)
  have hf_eq : ∀ i : Fin k,
      (if (i : ℕ) < n₀ then coordCLM4 0
       else if (i : ℕ) < n₀ + n₁ then coordCLM4 1
       else if (i : ℕ) < n₀ + n₁ + n₂ then coordCLM4 2
       else coordCLM4 3) v = f i := fun i => by dsimp only [f]; split_ifs <;> rfl
  simp_rw [hf_eq]
  have hcard_Ico : ∀ (a b : ℕ), a ≤ b → b ≤ k →
      (Finset.univ.filter fun i : Fin k => a ≤ (i : ℕ) ∧ (i : ℕ) < b).card = b - a := by
    intro a b hab hbk
    have hbij : Finset.univ.filter (fun i : Fin k => a ≤ (i : ℕ) ∧ (i : ℕ) < b) =
        (Finset.range (b - a)).attach.image (fun m => ⟨a + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨i.1 - a, by omega, by omega⟩
      · rintro ⟨m, hm, heq⟩; omega
    rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)), Finset.card_attach, Finset.card_range]
  -- Split Fin k into 4 disjoint intervals [0, n₀), [n₀, n₀+n₁), [n₀+n₁, n₀+n₁+n₂), [n₀+n₁+n₂, k)
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => (i : ℕ) < n₀)]
  have hp0 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₀), f i = ((v.ofLp 0 : ℂ)) ^ n₀ := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₀), f i = (v.ofLp 0 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp [f, hi.2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have heq : Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₀) =
        Finset.univ.filter (fun i : Fin k => 0 ≤ (i : ℕ) ∧ (i : ℕ) < n₀) := by ext i; simp
    rw [heq, hcard_Ico 0 n₀ (Nat.zero_le _) (by omega), Nat.sub_zero]
  rw [hp0]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀))
    (fun i : Fin k => (i : ℕ) < n₀ + n₁)]
  have hp1 : ∏ i ∈ (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter (fun i : Fin k => (i : ℕ) < n₀ + n₁), f i =
      ((v.ofLp 1 : ℂ)) ^ n₁ := by
    have heq : (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter (fun i : Fin k => (i : ℕ) < n₀ + n₁) =
        Finset.univ.filter (fun i : Fin k => n₀ ≤ (i : ℕ) ∧ (i : ℕ) < n₀ + n₁) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rw [heq]
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => n₀ ≤ (i : ℕ) ∧ (i : ℕ) < n₀ + n₁), f i = (v.ofLp 1 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi
      have h1 : ¬((i : ℕ) < n₀) := by omega
      simp [f, h1, hi.2.2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_Ico n₀ (n₀ + n₁) (by omega) (by omega),
      Nat.add_sub_cancel_left]
  rw [hp1]
  rw [← Finset.prod_filter_mul_prod_filter_not
    ((Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁))
    (fun i : Fin k => (i : ℕ) < n₀ + n₁ + n₂)]
  have hp2 : ∏ i ∈ ((Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter
      (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁)).filter (fun i : Fin k => (i : ℕ) < n₀ + n₁ + n₂), f i =
      ((v.ofLp 2 : ℂ)) ^ n₂ := by
    have heq : ((Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter
        (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁)).filter (fun i : Fin k => (i : ℕ) < n₀ + n₁ + n₂) =
        Finset.univ.filter (fun i : Fin k => n₀ + n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₀ + n₁ + n₂) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
    rw [heq]
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => n₀ + n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₀ + n₁ + n₂),
        f i = (v.ofLp 2 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi
      have h1 : ¬((i : ℕ) < n₀) := by omega
      have h2 : ¬((i : ℕ) < n₀ + n₁) := by omega
      simp [f, h1, h2, hi.2.2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_Ico (n₀ + n₁) (n₀ + n₁ + n₂) (by omega) (by omega),
      Nat.add_sub_cancel_left]
  have hp3 : ∏ i ∈ ((Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter
      (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁)).filter (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁ + n₂), f i =
      ((v.ofLp 3 : ℂ)) ^ n₃ := by
    have heq : ((Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₀)).filter
        (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁)).filter (fun i : Fin k => ¬(i : ℕ) < n₀ + n₁ + n₂) =
        Finset.univ.filter (fun i : Fin k => n₀ + n₁ + n₂ ≤ (i : ℕ) ∧ (i : ℕ) < k) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact ⟨fun h => ⟨h.2, i.2⟩, fun h => ⟨⟨by omega, by omega⟩, h.1⟩⟩
    rw [heq]
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => n₀ + n₁ + n₂ ≤ (i : ℕ) ∧ (i : ℕ) < k),
        f i = (v.ofLp 3 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi
      have h1 : ¬((i : ℕ) < n₀) := by omega
      have h2 : ¬((i : ℕ) < n₀ + n₁) := by omega
      have h3 : ¬((i : ℕ) < n₀ + n₁ + n₂) := by omega
      simp [f, h1, h2, h3]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard_Ico (n₀ + n₁ + n₂) k (by omega) le_rfl]
    have : k - (n₀ + n₁ + n₂) = n₃ := by omega
    rw [this]
  rw [hp2, hp3]; ring

/-- 4-variable complex-to-real `C^∞` smoothness at the center `p₀` of a 4D complex polydisc:
if `f : ℂ → ℂ → ℂ → ℂ → ℂ` is separately holomorphic and bounded by `M` on
`ball (p₀ 0) r₀ ×ˢ ball (p₀ 1) r₁ ×ˢ ball (p₀ 2) r₂ ×ˢ ball (p₀ 3) r₃`, then
`p ↦ (f (p 0) (p 1) (p 2) (p 3)).re` is `ContDiffAt ℝ ⊤` at `p₀`! -/
theorem holo_polydisc4_real_contDiffAt
    {f : ℂ → ℂ → ℂ → ℂ → ℂ} {p₀ : EuclideanSpace ℝ (Fin 4)} {r₀ r₁ r₂ r₃ M : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hM : 0 ≤ M)
    (hf₀ : ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r₁, ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r₂, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r₃,
      DifferentiableOn ℂ (fun w₀ => f w₀ w₁ w₂ w₃) (ball (p₀.ofLp 0 : ℂ) r₀))
    (hf₁ : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r₀, ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r₂, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r₃,
      DifferentiableOn ℂ (fun w₁ => f w₀ w₁ w₂ w₃) (ball (p₀.ofLp 1 : ℂ) r₁))
    (hf₂ : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r₀, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r₁, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r₃,
      DifferentiableOn ℂ (fun w₂ => f w₀ w₁ w₂ w₃) (ball (p₀.ofLp 2 : ℂ) r₂))
    (hf₃ : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r₀, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r₁, ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r₂,
      DifferentiableOn ℂ (fun w₃ => f w₀ w₁ w₂ w₃) (ball (p₀.ofLp 3 : ℂ) r₃))
    (hbd : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r₀, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r₁,
      ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r₂, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r₃, ‖f w₀ w₁ w₂ w₃‖ ≤ M) :
    ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
      (f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ := by
  let fC : EuclideanSpace ℝ (Fin 4) → ℂ := fun p => f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)
  set a₀ : ℂ := (p₀.ofLp 0 : ℂ); set a₁ : ℂ := (p₀.ofLp 1 : ℂ)
  set a₂ : ℂ := (p₀.ofLp 2 : ℂ); set a₃ : ℂ := (p₀.ofLp 3 : ℂ)
  set δ : ℝ := min (min (r₀ / 2) (r₁ / 2)) (min (r₂ / 2) (r₃ / 2))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ0 : δ ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hcb0 : closedBall a₀ (r₀ / 2) ⊆ ball a₀ r₀ := closedBall_subset_ball (half_lt_self hr₀)
  have hcb1 : closedBall a₁ (r₁ / 2) ⊆ ball a₁ r₁ := closedBall_subset_ball (half_lt_self hr₁)
  have hcb2 : closedBall a₂ (r₂ / 2) ⊆ ball a₂ r₂ := closedBall_subset_ball (half_lt_self hr₂)
  have hcb3 : closedBall a₃ (r₃ / 2) ⊆ ball a₃ r₃ := closedBall_subset_ball (half_lt_self hr₃)
  -- Iterated derivatives at a₃, a₂, a₁, a₀
  let g₃ : ℕ → ℂ → ℂ → ℂ → ℂ := fun n₃ w₀ w₁ w₂ => iteratedDeriv n₃ (fun w₃ => f w₀ w₁ w₂ w₃) a₃
  have hg₃_holo₀ : ∀ n₃, ∀ w₁ ∈ ball a₁ r₁, ∀ w₂ ∈ ball a₂ r₂, DifferentiableOn ℂ (fun w₀ => g₃ n₃ w₀ w₁ w₂) (ball a₀ r₀) :=
    fun n₃ w₁ hw₁ w₂ hw₂ => holo_iteratedDeriv_param_of_separately_holo n₃ hM
      (fun w₃ hw₃ => hf₀ w₁ hw₁ w₂ hw₂ w₃ hw₃) (fun w₀ hw₀ => hf₃ w₀ hw₀ w₁ hw₁ w₂ hw₂)
      (fun w₀ hw₀ w₃ hw₃ => hbd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃) a₃ (mem_ball_self hr₃)
  have hg₃_holo₁ : ∀ n₃, ∀ w₀ ∈ ball a₀ r₀, ∀ w₂ ∈ ball a₂ r₂, DifferentiableOn ℂ (fun w₁ => g₃ n₃ w₀ w₁ w₂) (ball a₁ r₁) :=
    fun n₃ w₀ hw₀ w₂ hw₂ => holo_iteratedDeriv_param_of_separately_holo n₃ hM
      (fun w₃ hw₃ => hf₁ w₀ hw₀ w₂ hw₂ w₃ hw₃) (fun w₁ hw₁ => hf₃ w₀ hw₀ w₁ hw₁ w₂ hw₂)
      (fun w₁ hw₁ w₃ hw₃ => hbd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃) a₃ (mem_ball_self hr₃)
  have hg₃_holo₂ : ∀ n₃, ∀ w₀ ∈ ball a₀ r₀, ∀ w₁ ∈ ball a₁ r₁, DifferentiableOn ℂ (fun w₂ => g₃ n₃ w₀ w₁ w₂) (ball a₂ r₂) :=
    fun n₃ w₀ hw₀ w₁ hw₁ => holo_iteratedDeriv_param_of_separately_holo n₃ hM
      (fun w₃ hw₃ => hf₂ w₀ hw₀ w₁ hw₁ w₃ hw₃) (fun w₂ hw₂ => hf₃ w₀ hw₀ w₁ hw₁ w₂ hw₂)
      (fun w₂ hw₂ w₃ hw₃ => hbd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃) a₃ (mem_ball_self hr₃)
  have hg₃_bd : ∀ n₃, ∀ w₀ ∈ ball a₀ r₀, ∀ w₁ ∈ ball a₁ r₁, ∀ w₂ ∈ ball a₂ r₂,
      ‖g₃ n₃ w₀ w₁ w₂‖ ≤ (n₃.factorial : ℝ) * M / (r₃ / 2) ^ n₃ := fun n₃ w₀ hw₀ w₁ hw₁ w₂ hw₂ => by
    have h := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₃) hM
      (hf₃ w₀ hw₀ w₁ hw₁ w₂ hw₂) (fun w₃ hw₃ => hbd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃) n₃ (mem_ball_self (half_pos hr₃))
    rwa [sub_half] at h
  let coeff : ℕ → ℕ → ℕ → ℕ → ℂ := fun n₀ n₁ n₂ n₃ =>
    ((n₀.factorial : ℂ)⁻¹ * (n₁.factorial : ℂ)⁻¹ * (n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹) *
      iteratedDeriv n₀ (fun w₀ => iteratedDeriv n₁ (fun w₁ => iteratedDeriv n₂ (fun w₂ => g₃ n₃ w₀ w₁ w₂) a₂) a₁) a₀
  have hcoeff_bd : ∀ n₀ n₁ n₂ n₃ : ℕ,
      ‖coeff n₀ n₁ n₂ n₃‖ ≤ M / ((r₀ / 2) ^ n₀ * (r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂ * (r₃ / 2) ^ n₃) := by
    intro n₀ n₁ n₂ n₃
    have hpd := norm_holo_polydisc_pderiv_le hr₀ hr₁ hr₂ (by positivity)
      (hg₃_holo₀ n₃) (hg₃_holo₁ n₃) (hg₃_holo₂ n₃) (hg₃_bd n₃)
      n₀ n₁ n₂ (mem_ball_self (half_pos hr₀)) (mem_ball_self (half_pos hr₁)) (mem_ball_self (half_pos hr₂))
    dsimp only [coeff]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
    have hf0 : (0 : ℝ) < (n₀.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₀)
    have hf1 : (0 : ℝ) < (n₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₁)
    have hf2 : (0 : ℝ) < (n₂.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₂)
    have hf3 : (0 : ℝ) < (n₃.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₃)
    calc _ ≤ (n₀.factorial : ℝ)⁻¹ * (n₁.factorial : ℝ)⁻¹ * (n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹ *
          ((n₀.factorial : ℝ) * (n₁.factorial : ℝ) * (n₂.factorial : ℝ) *
            ((n₃.factorial : ℝ) * M / (r₃ / 2) ^ n₃) /
            ((r₀ / 2) ^ n₀ * (r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂)) := by gcongr
      _ = M / ((r₀ / 2) ^ n₀ * (r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂ * (r₃ / 2) ^ n₃) := by
          field_simp [ne_of_gt hf0, ne_of_gt hf1, ne_of_gt hf2, ne_of_gt hf3,
            ne_of_gt (half_pos hr₀), ne_of_gt (half_pos hr₁), ne_of_gt (half_pos hr₂), ne_of_gt (half_pos hr₃)]
  have hcoeff_bd_δ : ∀ n₀ n₁ n₂ n₃ : ℕ, ‖coeff n₀ n₁ n₂ n₃‖ ≤ M / δ ^ (n₀ + n₁ + n₂ + n₃) := fun n₀ n₁ n₂ n₃ => by
    refine (hcoeff_bd n₀ n₁ n₂ n₃).trans ?_
    rw [pow_add, pow_add, pow_add]
    exact div_le_div_of_nonneg_left hM (by positivity)
      (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hδ_pos.le hδ0 n₀)
        (pow_le_pow_left₀ hδ_pos.le hδ1 n₁) (by positivity) (by positivity))
        (pow_le_pow_left₀ hδ_pos.le hδ2 n₂) (by positivity) (by positivity))
        (pow_le_pow_left₀ hδ_pos.le hδ3 n₃) (by positivity) (by positivity))
  -- Construct 4-variable formal power series P at p₀
  let P : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 4)) ℂ := fun k =>
    ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k + 1 - n₀),
      ∑ n₂ ∈ Finset.range (k + 1 - n₀ - n₁),
        coeff n₀ n₁ n₂ (k - n₀ - n₁ - n₂) • monoMultilinear4 k n₀ n₁ n₂
  have hP_norm : ∀ k : ℕ, ‖P k‖ ≤ ((k : ℝ) + 1) ^ 3 * M / δ ^ k := fun k => by
    dsimp only [P]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n₀ ∈ Finset.range (k + 1), _
        ≤ ∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k + 1 - n₀),
            ∑ n₂ ∈ Finset.range (k + 1 - n₀ - n₁), ‖coeff n₀ n₁ n₂ (k - n₀ - n₁ - n₂) • monoMultilinear4 k n₀ n₁ n₂‖ :=
          Finset.sum_le_sum fun n₀ _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ _ => norm_sum_le _ _)
      _ ≤ ∑ _n₀ ∈ Finset.range (k + 1), ∑ _n₁ ∈ Finset.range (k + 1), ∑ _n₂ ∈ Finset.range (k + 1), (M / δ ^ k) := by
          refine Finset.sum_le_sum fun n₀ hn₀ => ?_
          have hn₀_le : n₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn₀)
          refine (Finset.sum_le_sum fun n₁ hn₁ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
          have hn₁_le : n₀ + n₁ ≤ k := by have := Finset.mem_range.mp hn₁; omega
          refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity))
          have hn₂_le : n₀ + n₁ + n₂ ≤ k := by have := Finset.mem_range.mp hn₂; omega
          have hsum_k : n₀ + n₁ + n₂ + (k - n₀ - n₁ - n₂) = k := by omega
          rw [norm_smul]
          calc ‖coeff n₀ n₁ n₂ (k - n₀ - n₁ - n₂)‖ * ‖monoMultilinear4 k n₀ n₁ n₂‖
              ≤ (M / δ ^ (n₀ + n₁ + n₂ + (k - n₀ - n₁ - n₂))) * 1 :=
                mul_le_mul (hcoeff_bd_δ n₀ n₁ n₂ (k - n₀ - n₁ - n₂)) (monoMultilinear4_norm_le k n₀ n₁ n₂)
                  (norm_nonneg _) (by positivity)
            _ = M / δ ^ k := by rw [hsum_k, mul_one]
      _ = ((k : ℝ) + 1) ^ 3 * M / δ ^ k := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  -- Radius of P is ≥ δ / 2 (even simpler: ((k+1) * (1/2)^(k/3))^3 ≤ C for r' = δ / 2!)
  set r_rad : NNReal := ⟨δ / 2, (half_pos hδ_pos).le⟩
  have hP_rad : (r_rad : ENNReal) ≤ P.radius := by
    -- For q = 1/2, (k + 1)^3 * (1/2)^k ≤ 216 for all k!
    -- Even easier: (k + 1) * (1 / 2^(1/3))^k ≤ C, or just (1 + 1/4)^k ≥ 1 + k/4, and (5/4)^3 = 125/64 < 2!
    -- So 2^k = ((5/4)^3 * (128/125))^k ≥ ((1 + k/4)^3) = (1 + k/4)^3 ≥ ((k+1)/4)^3!
    -- Hence (k + 1)^3 * (1/2)^k ≤ 64 for EVERY k : ℕ!!
    refine P.le_radius_of_bound (64 * M) fun k => ?_
    have hpow_ge : (1 + (k : ℝ) / 4) ≤ (5 / 4 : ℝ) ^ k := by
      have h1 : (5 / 4 : ℝ) = 1 + (1 / 4 : ℝ) := by norm_num
      rw [h1]
      simpa [div_eq_mul_inv, mul_comm] using one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 / 4 : ℝ)) k
    have hcube : ((k : ℝ) + 1) ^ 3 ≤ 64 * (2 : ℝ) ^ k := by
      have h1 : ((k : ℝ) + 1) / 4 ≤ 1 + (k : ℝ) / 4 := by linarith
      have h2 : (((k : ℝ) + 1) / 4) ^ 3 ≤ ((5 / 4 : ℝ) ^ k) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (h1.trans hpow_ge) 3
      have h3 : ((5 / 4 : ℝ) ^ k) ^ 3 ≤ (2 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 3, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by norm_num : (5 / 4 : ℝ) ^ 3 ≤ 2) k
      have h4 : (((k : ℝ) + 1) / 4) ^ 3 = ((k : ℝ) + 1) ^ 3 / 64 := by rw [div_pow]; norm_num
      rw [h4, div_le_iff₀ (by norm_num : (0 : ℝ) < 64)] at h2
      linarith [h2, h3]
    have hdiv_le : ((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k ≤ 64 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hcube
    have hPk := hP_norm k
    calc ‖P k‖ * (r_rad : ℝ) ^ k
        ≤ (((k : ℝ) + 1) ^ 3 * M / δ ^ k) * (δ / 2) ^ k :=
          mul_le_mul_of_nonneg_right hPk (pow_nonneg (half_pos hδ_pos).le k)
      _ = (((k : ℝ) + 1) ^ 3 * (1 / 2 : ℝ) ^ k) * M := by
          rw [div_pow, one_div, inv_pow]; field_simp [ne_of_gt hδ_pos]
      _ ≤ 64 * M := mul_le_mul_of_nonneg_right hdiv_le hM
  -- Show HasFPowerSeriesOnBall fC P p₀ r_rad
  have hP_sum : ∀ {y : EuclideanSpace ℝ (Fin 4)}, y ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 4)) (r_rad : ENNReal) →
      HasSum (fun k : ℕ => P k (fun _ => y)) (fC (p₀ + y)) := by
    intro y hy
    have hy_norm : ‖y‖ < δ / 2 := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hδ_pos)).mp hy
    have hy_lt_δ : ‖y‖ < δ := lt_trans hy_norm (half_lt_self hδ_pos)
    have hy0 : ‖(y.ofLp 0 : ℂ)‖ < r₀ / 2 := by rw [Complex.norm_real]; exact lt_of_le_of_lt (PiLp.norm_apply_le y 0) (lt_of_lt_of_le hy_lt_δ hδ0)
    have hy1 : ‖(y.ofLp 1 : ℂ)‖ < r₁ / 2 := by rw [Complex.norm_real]; exact lt_of_le_of_lt (PiLp.norm_apply_le y 1) (lt_of_lt_of_le hy_lt_δ hδ1)
    have hy2 : ‖(y.ofLp 2 : ℂ)‖ < r₂ / 2 := by rw [Complex.norm_real]; exact lt_of_le_of_lt (PiLp.norm_apply_le y 2) (lt_of_lt_of_le hy_lt_δ hδ2)
    have hy3 : ‖(y.ofLp 3 : ℂ)‖ < r₃ / 2 := by rw [Complex.norm_real]; exact lt_of_le_of_lt (PiLp.norm_apply_le y 3) (lt_of_lt_of_le hy_lt_δ hδ3)
    have hp0_in : a₀ + (y.ofLp 0 : ℂ) ∈ ball a₀ r₀ := hcb0 (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hy0.le))
    have hp1_in : a₁ + (y.ofLp 1 : ℂ) ∈ ball a₁ r₁ := hcb1 (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hy1.le))
    have hp2_in : a₂ + (y.ofLp 2 : ℂ) ∈ ball a₂ r₂ := hcb2 (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hy2.le))
    -- 4 nested 1D Taylor expansions
    have hT3 : HasSum (fun n₃ : ℕ => ((n₃.factorial : ℂ)⁻¹ * g₃ n₃ (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) (a₂ + y.ofLp 2)) * (y.ofLp 3 : ℂ) ^ n₃)
        (f (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) (a₂ + y.ofLp 2) (a₃ + y.ofLp 3)) :=
      hasSum_taylor_of_holo_ball (half_pos hr₃) ((hf₃ _ hp0_in _ hp1_in _ hp2_in).mono hcb3) hy3
    have hT2 : ∀ n₃ : ℕ, HasSum (fun n₂ : ℕ =>
        ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ * iteratedDeriv n₂ (fun w₂ => g₃ n₃ (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) w₂) a₂) * (y.ofLp 2 : ℂ) ^ n₂)
        ((n₃.factorial : ℂ)⁻¹ * g₃ n₃ (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) (a₂ + y.ofLp 2)) := fun n₃ =>
      ((hasSum_taylor_of_holo_ball (half_pos hr₂) ((hg₃_holo₂ n₃ _ hp0_in _ hp1_in).mono hcb2) hy2).mul_left ((n₃.factorial : ℂ)⁻¹)).congr_fun
        fun n₂ => by ring
    have hT1 : ∀ n₂ n₃ : ℕ, HasSum (fun n₁ : ℕ =>
        ((n₁.factorial : ℂ)⁻¹ * (n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ *
          iteratedDeriv n₁ (fun w₁ => iteratedDeriv n₂ (fun w₂ => g₃ n₃ (a₀ + y.ofLp 0) w₁ w₂) a₂) a₁) * (y.ofLp 1 : ℂ) ^ n₁)
        ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ * iteratedDeriv n₂ (fun w₂ => g₃ n₃ (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) w₂) a₂) := by
      intro n₂ n₃
      have hholo₁ : DifferentiableOn ℂ (fun w₁ => iteratedDeriv n₂ (fun w₂ => g₃ n₃ (a₀ + y.ofLp 0) w₁ w₂) a₂) (ball a₁ r₁) :=
        holo_iteratedDeriv_param_of_separately_holo n₂ (by positivity)
          (fun w₂ hw₂ => hg₃_holo₁ n₃ _ hp0_in w₂ hw₂) (fun w₁ hw₁ => hg₃_holo₂ n₃ _ hp0_in w₁ hw₁)
          (fun w₁ hw₁ w₂ hw₂ => hg₃_bd n₃ _ hp0_in w₁ hw₁ w₂ hw₂) a₂ (mem_ball_self hr₂)
      exact ((hasSum_taylor_of_holo_ball (half_pos hr₁) (hholo₁.mono hcb1) hy1).mul_left
        ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹)).congr_fun fun n₁ => by ring
    have hT0 : ∀ n₁ n₂ n₃ : ℕ, HasSum (fun n₀ : ℕ => coeff n₀ n₁ n₂ n₃ * (y.ofLp 0 : ℂ) ^ n₀)
        ((n₁.factorial : ℂ)⁻¹ * (n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ *
          iteratedDeriv n₁ (fun w₁ => iteratedDeriv n₂ (fun w₂ => g₃ n₃ (a₀ + y.ofLp 0) w₁ w₂) a₂) a₁) := by
      intro n₁ n₂ n₃
      let h₂ : ℂ → ℂ → ℂ := fun w₀ w₁ => iteratedDeriv n₂ (fun w₂ => g₃ n₃ w₀ w₁ w₂) a₂
      have hh₂_0 : ∀ w₁ ∈ ball a₁ r₁, DifferentiableOn ℂ (fun w₀ => h₂ w₀ w₁) (ball a₀ r₀) :=
        fun w₁ hw₁ => holo_iteratedDeriv_param_of_separately_holo n₂ (by positivity)
          (fun w₂ hw₂ => hg₃_holo₀ n₃ w₁ hw₁ w₂ hw₂) (fun w₀ hw₀ => hg₃_holo₂ n₃ w₀ hw₀ w₁ hw₁)
          (fun w₀ hw₀ w₂ hw₂ => hg₃_bd n₃ w₀ hw₀ w₁ hw₁ w₂ hw₂) a₂ (mem_ball_self hr₂)
      have hh₂_1 : ∀ w₀ ∈ ball a₀ r₀, DifferentiableOn ℂ (fun w₁ => h₂ w₀ w₁) (ball a₁ r₁) :=
        fun w₀ hw₀ => holo_iteratedDeriv_param_of_separately_holo n₂ (by positivity)
          (fun w₂ hw₂ => hg₃_holo₁ n₃ w₀ hw₀ w₂ hw₂) (fun w₁ hw₁ => hg₃_holo₂ n₃ w₀ hw₀ w₁ hw₁)
          (fun w₁ hw₁ w₂ hw₂ => hg₃_bd n₃ w₀ hw₀ w₁ hw₁ w₂ hw₂) a₂ (mem_ball_self hr₂)
      have hh₂_bd : ∀ w₀ ∈ ball a₀ r₀, ∀ w₁ ∈ ball a₁ r₁,
          ‖h₂ w₀ w₁‖ ≤ (n₂.factorial : ℝ) * ((n₃.factorial : ℝ) * M / (r₃ / 2) ^ n₃) / (r₂ / 2) ^ n₂ := fun w₀ hw₀ w₁ hw₁ => by
        have h := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₂) (by positivity)
          (hg₃_holo₂ n₃ w₀ hw₀ w₁ hw₁) (fun w₂ hw₂ => hg₃_bd n₃ w₀ hw₀ w₁ hw₁ w₂ hw₂) n₂ (mem_ball_self (half_pos hr₂))
        rwa [sub_half] at h
      have hholo₀ : DifferentiableOn ℂ (fun w₀ => iteratedDeriv n₁ (fun w₁ => h₂ w₀ w₁) a₁) (ball a₀ r₀) :=
        holo_iteratedDeriv_param_of_separately_holo n₁ (by positivity) hh₂_0 hh₂_1 hh₂_bd a₁ (mem_ball_self hr₁)
      exact ((hasSum_taylor_of_holo_ball (half_pos hr₀) (hholo₀.mono hcb0) hy0).mul_left
        ((n₁.factorial : ℂ)⁻¹ * (n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹)).congr_fun fun n₀ => by
          dsimp only [coeff, h₂]; ring
    -- Absolute summability of the 4-fold series
    let term : ℕ × ℕ × ℕ × ℕ → ℂ := fun t =>
      coeff t.1 t.2.1 t.2.2.1 t.2.2.2 *
        (y.ofLp 0 : ℂ) ^ t.1 * (y.ofLp 1 : ℂ) ^ t.2.1 * (y.ofLp 2 : ℂ) ^ t.2.2.1 * (y.ofLp 3 : ℂ) ^ t.2.2.2
    have hq0 : ‖(y.ofLp 0 : ℂ)‖ / (r₀ / 2) < 1 := (div_lt_one (half_pos hr₀)).mpr hy0
    have hq1 : ‖(y.ofLp 1 : ℂ)‖ / (r₁ / 2) < 1 := (div_lt_one (half_pos hr₁)).mpr hy1
    have hq2 : ‖(y.ofLp 2 : ℂ)‖ / (r₂ / 2) < 1 := (div_lt_one (half_pos hr₂)).mpr hy2
    have hq3 : ‖(y.ofLp 3 : ℂ)‖ / (r₃ / 2) < 1 := (div_lt_one (half_pos hr₃)).mpr hy3
    have hterm_summable : Summable term := by
      have hprod_sum : Summable (fun t : ℕ × ℕ × ℕ × ℕ =>
          M * ((‖(y.ofLp 0 : ℂ)‖ / (r₀ / 2)) ^ t.1 *
            ((‖(y.ofLp 1 : ℂ)‖ / (r₁ / 2)) ^ t.2.1 *
              ((‖(y.ofLp 2 : ℂ)‖ / (r₂ / 2)) ^ t.2.2.1 * (‖(y.ofLp 3 : ℂ)‖ / (r₃ / 2)) ^ t.2.2.2)))) :=
        ((summable_geometric_of_lt_one (by positivity) hq0).mul_of_nonneg
          ((summable_geometric_of_lt_one (by positivity) hq1).mul_of_nonneg
            ((summable_geometric_of_lt_one (by positivity) hq2).mul_of_nonneg
              (summable_geometric_of_lt_one (by positivity) hq3)
              (fun _ => by positivity) (fun _ => by positivity))
            (fun _ => by positivity) (fun _ => by positivity))
          (fun _ => by positivity) (fun _ => by positivity)).mul_left M
      refine Summable.of_norm_bounded hprod_sum fun t => ?_
      dsimp only [term]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow]
      have hc := hcoeff_bd t.1 t.2.1 t.2.2.1 t.2.2.2
      calc _ ≤ (M / ((r₀ / 2) ^ t.1 * (r₁ / 2) ^ t.2.1 * (r₂ / 2) ^ t.2.2.1 * (r₃ / 2) ^ t.2.2.2)) *
              ‖(y.ofLp 0 : ℂ)‖ ^ t.1 * ‖(y.ofLp 1 : ℂ)‖ ^ t.2.1 * ‖(y.ofLp 2 : ℂ)‖ ^ t.2.2.1 * ‖(y.ofLp 3 : ℂ)‖ ^ t.2.2.2 := by gcongr
        _ = M * ((‖(y.ofLp 0 : ℂ)‖ / (r₀ / 2)) ^ t.1 *
              ((‖(y.ofLp 1 : ℂ)‖ / (r₁ / 2)) ^ t.2.1 *
                ((‖(y.ofLp 2 : ℂ)‖ / (r₂ / 2)) ^ t.2.2.1 * (‖(y.ofLp 3 : ℂ)‖ / (r₃ / 2)) ^ t.2.2.2))) := by
            have hmd : ∀ (M' x₀ x₁ x₂ x₃ d₀ d₁ d₂ d₃ : ℝ) (m₀ m₁ m₂ m₃ : ℕ),
                M' / (d₀ ^ m₀ * d₁ ^ m₁ * d₂ ^ m₂ * d₃ ^ m₃) * x₀ ^ m₀ * x₁ ^ m₁ * x₂ ^ m₂ * x₃ ^ m₃ =
                M' * ((x₀ / d₀) ^ m₀ * ((x₁ / d₁) ^ m₁ * ((x₂ / d₂) ^ m₂ * (x₃ / d₃) ^ m₃))) :=
              fun _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [div_pow, div_pow, div_pow, div_pow]; ring
            exact hmd M _ _ _ _ (r₀ / 2) (r₁ / 2) (r₂ / 2) (r₃ / 2) t.1 t.2.1 t.2.2.1 t.2.2.2
    -- Identify fC (p₀ + y) = ∑' t, term t
    have hfC_eq : fC (p₀ + y) = ∑' t : ℕ × ℕ × ℕ × ℕ, term t := by
      have hpy : fC (p₀ + y) = f (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) (a₂ + y.ofLp 2) (a₃ + y.ofLp 3) := by
        dsimp only [fC, a₀, a₁, a₂, a₃]; simp [PiLp.add_apply]
      rw [hpy, ← hT3.tsum_eq]
      have hinner3 : ∀ n₃ : ℕ,
          ((n₃.factorial : ℂ)⁻¹ * g₃ n₃ (a₀ + y.ofLp 0) (a₁ + y.ofLp 1) (a₂ + y.ofLp 2)) * (y.ofLp 3 : ℂ) ^ n₃ =
          ∑' n₂ : ℕ, ∑' n₁ : ℕ, ∑' n₀ : ℕ, term (n₀, n₁, n₂, n₃) := fun n₃ => by
        rw [← ((hT2 n₃).mul_right ((y.ofLp 3 : ℂ) ^ n₃)).tsum_eq]
        congr 1; ext n₂
        rw [← (((hT1 n₂ n₃).mul_right ((y.ofLp 2 : ℂ) ^ n₂)).mul_right ((y.ofLp 3 : ℂ) ^ n₃)).tsum_eq]
        congr 1; ext n₁
        have h1 := (((hT0 n₁ n₂ n₃).mul_right ((y.ofLp 1 : ℂ) ^ n₁)).mul_right ((y.ofLp 2 : ℂ) ^ n₂)).mul_right ((y.ofLp 3 : ℂ) ^ n₃)
        exact (h1.congr_fun fun n₀ => rfl).tsum_eq.symm
      simp_rw [hinner3]
      let e : (ℕ × ℕ × ℕ × ℕ) ≃ (ℕ × ℕ × ℕ × ℕ) :=
        { toFun := fun t => (t.2.2.2, t.2.2.1, t.2.1, t.1)
          invFun := fun t => (t.2.2.2, t.2.2.1, t.2.1, t.1)
          left_inv := fun ⟨_, _, _, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      have hsum_e : Summable (fun t : ℕ × ℕ × ℕ × ℕ => term (e.symm t)) :=
        hterm_summable.comp_injective e.symm.injective
      rw [← e.symm.tsum_eq]
      rw [hsum_e.tsum_prod' (fun n₃ => hsum_e.comp_injective (Prod.mk_right_injective n₃))]
      congr 1; ext n₃
      have hsum3 : Summable (fun p : ℕ × ℕ × ℕ => term (e.symm (n₃, p))) :=
        hsum_e.comp_injective (Prod.mk_right_injective n₃)
      rw [hsum3.tsum_prod' (fun n₂ => hsum3.comp_injective (Prod.mk_right_injective n₂))]
      congr 1; ext n₂
      have hsum2 : Summable (fun p : ℕ × ℕ => term (e.symm (n₃, n₂, p))) :=
        hsum3.comp_injective (Prod.mk_right_injective n₂)
      rw [hsum2.tsum_prod' (fun n₁ => hsum2.comp_injective (Prod.mk_right_injective n₁))]
      rfl
    -- Group by total degree k = n₀ + n₁ + n₂ + n₃
    have hP_eval : ∀ k : ℕ,
        HasSum (fun t : {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k} => term t.1) (P k (fun _ => y)) := fun k => by
      have hfib_fin : Finite {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k} := by
        refine Finite.of_injective
          (fun t : {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k} =>
            (⟨t.1.1, by omega⟩, ⟨t.1.2.1, by omega⟩, ⟨t.1.2.2.1, by omega⟩) :
              _ → Fin (k + 1) × Fin (k + 1) × Fin (k + 1)) ?_
        rintro ⟨⟨a0, a1, a2, a3⟩, ha⟩ ⟨⟨b0, b1, b2, b3⟩, hb⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        change a0 + a1 + a2 + a3 = k at ha
        change b0 + b1 + b2 + b3 = k at hb
        have ha3 : a3 = b3 := by omega
        exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext h.2.2 ha3)))
      let _instF : Fintype {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k} := Fintype.ofFinite _
      have hsum_eq : ∑ t : {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k}, term t.1 = P k (fun _ => y) := by
        symm
        dsimp only [P]
        simp only [sum_apply, smul_apply, smul_eq_mul]
        let S : Finset (Σ x : Σ n₀ : ℕ, ℕ, ℕ) :=
          ((Finset.range (k + 1)).sigma (fun n₀ => Finset.range (k + 1 - n₀))).sigma
            (fun p => Finset.range (k + 1 - p.1 - p.2))
        have hsig1 : ∀ n₀, (∑ n₁ ∈ Finset.range (k + 1 - n₀), ∑ n₂ ∈ Finset.range (k + 1 - n₀ - n₁),
            coeff n₀ n₁ n₂ (k - n₀ - n₁ - n₂) * monoMultilinear4 k n₀ n₁ n₂ (fun _ => y)) =
          ∑ p ∈ (Finset.range (k + 1 - n₀)).sigma (fun n₁ => Finset.range (k + 1 - n₀ - n₁)),
            coeff n₀ p.1 p.2 (k - n₀ - p.1 - p.2) * monoMultilinear4 k n₀ p.1 p.2 (fun _ => y) := fun n₀ =>
          (Finset.sum_sigma (Finset.range (k + 1 - n₀)) (fun n₁ => Finset.range (k + 1 - n₀ - n₁))
            (fun p => coeff n₀ p.1 p.2 (k - n₀ - p.1 - p.2) * monoMultilinear4 k n₀ p.1 p.2 (fun _ => y))).symm
        have hsig_all : (∑ n₀ ∈ Finset.range (k + 1), ∑ n₁ ∈ Finset.range (k + 1 - n₀),
            ∑ n₂ ∈ Finset.range (k + 1 - n₀ - n₁),
              coeff n₀ n₁ n₂ (k - n₀ - n₁ - n₂) * monoMultilinear4 k n₀ n₁ n₂ (fun _ => y)) =
          ∑ x ∈ S, coeff x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2) * monoMultilinear4 k x.1.1 x.1.2 x.2 (fun _ => y) := by
          dsimp only [S]
          rw [Finset.sum_sigma, Finset.sum_sigma]
        rw [hsig_all]
        refine Finset.sum_bij
          (fun x hx => ⟨(x.1.1, x.1.2, x.2, k - x.1.1 - x.1.2 - x.2), by
            simp only [S, Finset.mem_sigma, Finset.mem_range] at hx; dsimp only; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by
            simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
            exact Sigma.ext (Sigma.ext h.1 (heq_of_eq h.2.1)) (heq_of_eq h.2.2.1))
          (fun t _ => ⟨⟨⟨t.1.1, t.1.2.1⟩, t.1.2.2.1⟩, by
            simp only [S, Finset.mem_sigma, Finset.mem_range]; have := t.2; omega, by
            apply Subtype.ext; rcases t with ⟨⟨t0, t1, t2, t3⟩, ht⟩; dsimp only at ht ⊢
            have ht3 : k - t0 - t1 - t2 = t3 := by omega
            exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ht3))⟩)
          fun x hx => ?_
        simp only [S, Finset.mem_sigma, Finset.mem_range] at hx
        rw [monoMultilinear4_diag k x.1.1 x.1.2 x.2 (k - x.1.1 - x.1.2 - x.2) (by omega) y]
        dsimp only [term]; ring
      rw [← hsum_eq]
      exact hasSum_fintype _
    rw [hfC_eq]
    let e_fib := Equiv.sigmaFiberEquiv (fun t : ℕ × ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2.1 + t.2.2.2)
    have hsig : HasSum (fun s : Σ k : ℕ, {t : ℕ × ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = k} => term (e_fib s))
        (∑' t : ℕ × ℕ × ℕ × ℕ, term t) :=
      e_fib.hasSum_iff.mpr hterm_summable.hasSum
    exact hsig.sigma hP_eval
  have hps_ball : HasFPowerSeriesOnBall fC P p₀ (r_rad : ENNReal) :=
    { r_le := hP_rad
      r_pos := ENNReal.coe_pos.mpr (half_pos hδ_pos)
      hasSum := hP_sum }
  exact (Complex.reCLM.comp_hasFPowerSeriesOnBall hps_ball).hasFPowerSeriesAt.analyticAt.contDiffAt

/-! ### Part 2: Complex `θ`-Holomorphicity & Holomorphic Composition for `WPoly` -/

/-- Helper: exponential norm bound for `exp (2i (n θ + j φ))` on complex strips `|θ.im| ≤ r_θ`
and `|φ.im| ≤ M_φ`. -/
private lemma norm_exp_mode_le (n j : ℤ) {J : ℕ} (hj : j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ))
    {r_θ M_φ : ℝ} {θ φ : ℂ} (hθ : |θ.im| ≤ r_θ) (hφ : |φ.im| ≤ M_φ) :
    ‖Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖ ≤
      Real.exp (2 * (J : ℝ) * M_φ) * (Real.exp (2 * r_θ)) ^ n.natAbs := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hre : (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ)).re =
      -2 * (n : ℝ) * θ.im + -2 * (j : ℝ) * φ.im := by
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  rw [hre]
  have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hj_abs : |(j : ℝ)| ≤ (J : ℝ) := by
    rw [Finset.mem_Icc] at hj
    exact abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have h1 : -2 * (n : ℝ) * θ.im ≤ (n.natAbs : ℝ) * (2 * r_θ) := by
    have hle := le_abs_self (-2 * (n : ℝ) * θ.im)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), hn_abs] at hle
    have hmul : 2 * (n.natAbs : ℝ) * |θ.im| ≤ 2 * (n.natAbs : ℝ) * r_θ :=
      mul_le_mul_of_nonneg_left hθ (by positivity)
    linarith
  have h2 : -2 * (j : ℝ) * φ.im ≤ 2 * (J : ℝ) * M_φ := by
    have hle := le_abs_self (-2 * (j : ℝ) * φ.im)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
    have hmul : 2 * |(j : ℝ)| * |φ.im| ≤ 2 * (J : ℝ) * M_φ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hj_abs zero_le_two) hφ (abs_nonneg _) (by positivity)
    linarith
  linarith

/-- For ANY `WPoly` `F`, there exists a complex strip width `r_θ > 0` such that for any
`M_φ ≥ 0` there is a uniform bound `B ≥ 0` with both `F.eval` and `F.evalDTheta` separately
holomorphic and bounded by `B` on `{|θ.im| < r_θ} × {|φ.im| < M_φ} × ball s₀ rad × ball c₀ rad`,
AND for any open set `U ⊆ ℂ` and holomorphic maps `g₀, g₁, g₂, g₃ : ℂ → ℂ` into this domain,
`z ↦ F.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)` and `z ↦ F.evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)`
are holomorphic on `U`! -/
lemma wpoly_holo_strip {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) :
    ∃ r_θ : ℝ, 0 < r_θ ∧
      (∀ M_φ ≥ 0, ∃ B : ℝ, 0 ≤ B ∧
        ∀ θ φ s c : ℂ, |θ.im| ≤ r_θ → |φ.im| ≤ M_φ →
          s ∈ ball (s₀ : ℂ) rad → c ∈ ball (c₀ : ℂ) rad →
          ‖F.eval θ φ s c‖ ≤ B ∧ ‖F.evalDTheta θ φ s c‖ ≤ B) ∧
      (∀ {U : Set ℂ}, IsOpen U → ∀ {M_φ : ℝ}, 0 ≤ M_φ →
        ∀ {g₀ g₁ g₂ g₃ : ℂ → ℂ},
        DifferentiableOn ℂ g₀ U → DifferentiableOn ℂ g₁ U →
        DifferentiableOn ℂ g₂ U → DifferentiableOn ℂ g₃ U →
        (∀ z ∈ U, |(g₀ z).im| ≤ r_θ) → (∀ z ∈ U, |(g₁ z).im| ≤ M_φ) →
        (∀ z ∈ U, g₂ z ∈ ball (s₀ : ℂ) rad) → (∀ z ∈ U, g₃ z ∈ ball (c₀ : ℂ) rad) →
        DifferentiableOn ℂ (fun z => F.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => F.evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U) := by
  obtain ⟨A, q, hA, hq0, hq1, hd⟩ := F.geom_decay
  set q₁ : ℝ := (1 + q) / 2
  set q₂ : ℝ := (1 + q₁) / 2
  set q₃ : ℝ := (1 + q₂) / 2
  have hq₁_pos : 0 < q₁ := by dsimp only [q₁]; linarith
  have hq_le_q₁ : q ≤ q₁ := by dsimp only [q₁]; linarith
  have hq₁_lt_q₂ : q₁ < q₂ := by dsimp only [q₁, q₂]; linarith
  have hq₂_pos : 0 < q₂ := lt_trans hq₁_pos hq₁_lt_q₂
  have hq₂_lt_q₃ : q₂ < q₃ := by dsimp only [q₁, q₂, q₃]; linarith
  have hq₃_lt1 : q₃ < 1 := by dsimp only [q₁, q₂, q₃]; linarith
  set r_θ : ℝ := Real.log (q₂ / q₁) / 2
  have hrat_gt1 : 1 < q₂ / q₁ := (one_lt_div hq₁_pos).mpr hq₁_lt_q₂
  have hr_θ_pos : 0 < r_θ := half_pos (Real.log_pos hrat_gt1)
  have hexp_2r : Real.exp (2 * r_θ) = q₂ / q₁ := by
    dsimp only [r_θ]
    rw [show 2 * (Real.log (q₂ / q₁) / 2) = Real.log (q₂ / q₁) by ring, Real.exp_log (by positivity)]
  have hq_mul_exp : ∀ k : ℕ, q ^ k * (Real.exp (2 * r_θ)) ^ k ≤ q₂ ^ k := fun k => by
    rw [hexp_2r, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    calc q * (q₂ / q₁) ≤ q₁ * (q₂ / q₁) := mul_le_mul_of_nonneg_right hq_le_q₁ (by positivity)
      _ = q₂ := mul_div_cancel₀ q₂ (ne_of_gt hq₁_pos)
  -- Linear factor bound: 2 * k * q₂^k ≤ C_lin * q₃^k
  set t : ℝ := q₃ / q₂ - 1
  have ht_pos : 0 < t := by
    have : 1 < q₃ / q₂ := (one_lt_div hq₂_pos).mpr hq₂_lt_q₃
    dsimp only [t]; linarith
  have hlin_q : ∀ k : ℕ, 2 * (k : ℝ) * q₂ ^ k ≤ (2 / t) * q₃ ^ k := fun k => by
    have hpow : 1 + (k : ℝ) * t ≤ (q₃ / q₂) ^ k := by
      have : q₃ / q₂ = 1 + t := by dsimp only [t]; ring
      rw [this]; simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) k
    have hkt : (k : ℝ) * t ≤ (q₃ / q₂) ^ k := by linarith
    have hk_le : (k : ℝ) * q₂ ^ k ≤ (1 / t) * q₃ ^ k := by
      rw [div_pow] at hkt
      have h1 := mul_le_mul_of_nonneg_right hkt (pow_nonneg hq₂_pos.le k)
      rw [div_mul_cancel₀ _ (pow_ne_zero k (ne_of_gt hq₂_pos))] at h1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ht_pos]
      linarith
    calc 2 * (k : ℝ) * q₂ ^ k = 2 * ((k : ℝ) * q₂ ^ k) := by ring
      _ ≤ 2 * (1 / t * q₃ ^ k) := by linarith
      _ = (2 / t) * q₃ ^ k := by ring
  have hcard : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2 * J + 1 := by rw [Int.card_Icc]; omega
  -- Term bounds for F.eval and F.evalDTheta
  have hterm_eval : ∀ (M_φ : ℝ) (_hMφ : 0 ≤ M_φ) (n : ℤ) {θ φ s c : ℂ},
      |θ.im| ≤ r_θ → |φ.im| ≤ M_φ → s ∈ ball (s₀ : ℂ) rad → c ∈ ball (c₀ : ℂ) rad →
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖ ≤
        (((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ)) * q₂ ^ n.natAbs := by
    intro M_φ _ n θ φ s c hθ hφ hs hc
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), ‖F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖
        ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (A * Real.exp (2 * (J : ℝ) * M_φ) * q₂ ^ n.natAbs) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul]
          have hc_bd : ‖F.coeff n j s c‖ ≤ A * q ^ n.natAbs := (F.maj_bound n j s hs c hc).trans (hd n j)
          have he_bd := norm_exp_mode_le n j hj hθ hφ
          calc ‖F.coeff n j s c‖ * ‖Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖
              ≤ (A * q ^ n.natAbs) * (Real.exp (2 * (J : ℝ) * M_φ) * (Real.exp (2 * r_θ)) ^ n.natAbs) :=
                mul_le_mul hc_bd he_bd (norm_nonneg _) (by positivity)
            _ = A * Real.exp (2 * (J : ℝ) * M_φ) * (q ^ n.natAbs * (Real.exp (2 * r_θ)) ^ n.natAbs) := by ring
            _ ≤ A * Real.exp (2 * (J : ℝ) * M_φ) * q₂ ^ n.natAbs :=
                mul_le_mul_of_nonneg_left (hq_mul_exp n.natAbs) (by positivity)
      _ = (((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ)) * q₂ ^ n.natAbs := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  have hterm_dθ : ∀ (M_φ : ℝ) (_hMφ : 0 ≤ M_φ) (n : ℤ) {θ φ s c : ℂ},
      |θ.im| ≤ r_θ → |φ.im| ≤ M_φ → s ∈ ball (s₀ : ℂ) rad → c ∈ ball (c₀ : ℂ) rad →
      ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          2 * Complex.I * (n : ℂ) * F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖ ≤
        (((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ) * (2 / t)) * q₃ ^ n.natAbs := by
    intro M_φ _ n θ φ s c hθ hφ hs hc
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          ‖2 * Complex.I * (n : ℂ) * F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖
        ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (A * Real.exp (2 * (J : ℝ) * M_φ) * (2 / t) * q₃ ^ n.natAbs) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
            Complex.norm_intCast]
          have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rw [hn_abs]
          have hc_bd : ‖F.coeff n j s c‖ ≤ A * q ^ n.natAbs := (F.maj_bound n j s hs c hc).trans (hd n j)
          have he_bd := norm_exp_mode_le n j hj hθ hφ
          calc 2 * (n.natAbs : ℝ) * ‖F.coeff n j s c‖ * ‖Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖
              ≤ 2 * (n.natAbs : ℝ) * (A * q ^ n.natAbs) *
                  (Real.exp (2 * (J : ℝ) * M_φ) * (Real.exp (2 * r_θ)) ^ n.natAbs) := by gcongr
            _ = A * Real.exp (2 * (J : ℝ) * M_φ) * (2 * (n.natAbs : ℝ) * (q ^ n.natAbs * (Real.exp (2 * r_θ)) ^ n.natAbs)) := by ring
            _ ≤ A * Real.exp (2 * (J : ℝ) * M_φ) * (2 * (n.natAbs : ℝ) * q₂ ^ n.natAbs) := by
                gcongr; exact hq_mul_exp n.natAbs
            _ ≤ A * Real.exp (2 * (J : ℝ) * M_φ) * ((2 / t) * q₃ ^ n.natAbs) :=
                mul_le_mul_of_nonneg_left (hlin_q n.natAbs) (by positivity)
            _ = A * Real.exp (2 * (J : ℝ) * M_φ) * (2 / t) * q₃ ^ n.natAbs := by ring
      _ = (((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ) * (2 / t)) * q₃ ^ n.natAbs := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
  refine ⟨r_θ, hr_θ_pos, ?_, ?_⟩
  · intro M_φ hMφ
    let C₁ := ((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ)
    let C₂ := C₁ * (2 / t)
    have hsum1 : Summable (fun n : ℤ => C₁ * q₂ ^ n.natAbs) :=
      summable_geom_int (by positivity) hq₂_pos.le (lt_trans hq₂_lt_q₃ hq₃_lt1)
    have hsum2 : Summable (fun n : ℤ => C₂ * q₃ ^ n.natAbs) :=
      summable_geom_int (by positivity) (by positivity) hq₃_lt1
    refine ⟨max (∑' n : ℤ, C₁ * q₂ ^ n.natAbs) (∑' n : ℤ, C₂ * q₃ ^ n.natAbs),
      le_trans (tsum_nonneg fun n => by positivity) (le_max_left _ _), fun θ φ s c hθ hφ hs hc => ?_⟩
    constructor
    · have hsm : Summable (fun n : ℤ => ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_eval M_φ hMφ n hθ hφ hs hc) hsum1
      refine (norm_tsum_le_tsum_norm hsm).trans ?_
      exact (hsm.tsum_le_tsum (fun n => hterm_eval M_φ hMφ n hθ hφ hs hc) hsum1).trans (le_max_left _ _)
    · have hsm : Summable (fun n : ℤ => ‖∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
          2 * Complex.I * (n : ℂ) * F.coeff n j s c * Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hterm_dθ M_φ hMφ n hθ hφ hs hc) hsum2
      refine (norm_tsum_le_tsum_norm hsm).trans ?_
      exact (hsm.tsum_le_tsum (fun n => hterm_dθ M_φ hMφ n hθ hφ hs hc) hsum2).trans (le_max_right _ _)
  · intro U hU M_φ hMφ g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃
    have hcoeff_comp : ∀ n j, DifferentiableOn ℂ (fun z => F.coeff n j (g₂ z) (g₃ z)) U := fun n j z hz => by
      have h2d := holo2_differentiableAt_prod (F.maj_nonneg n j)
        (fun c hc => F.holo_s n j c hc) (fun s hs => F.holo_c n j s hs)
        (fun s hs c hc => F.maj_bound n j s hs c hc) (hm₂ z hz) (hm₃ z hz)
      have hpair : DifferentiableWithinAt ℂ (fun w => (g₂ w, g₃ w)) U z :=
        (hg₂ z hz).prodMk (hg₃ z hz)
      exact h2d.comp_differentiableWithinAt z hpair
    have hexp_comp : ∀ n j, DifferentiableOn ℂ (fun z => Complex.exp (2 * Complex.I * ((n : ℂ) * g₀ z + (j : ℂ) * g₁ z))) U :=
      fun n j => Complex.differentiable_exp.comp_differentiableOn
        ((differentiableOn_const _).mul (((differentiableOn_const _).mul hg₀).add ((differentiableOn_const _).mul hg₁)))
    let C₁ := ((2 * J + 1 : ℕ) : ℝ) * A * Real.exp (2 * (J : ℝ) * M_φ)
    let C₂ := C₁ * (2 / t)
    have hsum1 : Summable (fun n : ℤ => C₁ * q₂ ^ n.natAbs) :=
      summable_geom_int (by positivity) hq₂_pos.le (lt_trans hq₂_lt_q₃ hq₃_lt1)
    have hsum2 : Summable (fun n : ℤ => C₂ * q₃ ^ n.natAbs) :=
      summable_geom_int (by positivity) (by positivity) hq₃_lt1
    constructor
    · exact WPoly.differentiableOn_tsum_int hU hsum1
        (fun n => DifferentiableOn.fun_sum fun j _ => (hcoeff_comp n j).mul (hexp_comp n j))
        (fun n z hz => hterm_eval M_φ hMφ n (hm₀ z hz) (hm₁ z hz) (hm₂ z hz) (hm₃ z hz))
    · exact WPoly.differentiableOn_tsum_int hU hsum2
        (fun n => DifferentiableOn.fun_sum fun j _ =>
          ((differentiableOn_const _).mul (hcoeff_comp n j)).mul (hexp_comp n j))
        (fun n z hz => hterm_dθ M_φ hMφ n (hm₀ z hz) (hm₁ z hz) (hm₂ z hz) (hm₃ z hz))

/-! ### Part 3: Separate Holomorphicity in `(φ, s, c)` and Joint `C^∞` Smoothness of Averaging Objects -/

section SmoothAvg

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-- Separate holomorphicity in `(φ, s, c)` of `remPhi` and `remS` at fixed real `θ`,
on `{|φ.im| < δ_φ} × ball s₀ (radQ R₀ 8) × ball c₀ (radQ R₀ 8)`, whenever `s + Δs ∈ ball s₀ (radQ R₀ 7)`
and `detDW ≠ 0` on that domain! -/
theorem differentiableOn_remPhi_remS_3D (δφ : ℂ → ℂ) (hδφ_holo : DifferentiableOn ℂ δφ (ball (s₀ : ℂ) (radQ R₀ 7)))
    {δ_φ : ℝ} (hδ : 0 < δ_φ) (θ : ℝ)
    {M_φ : ℝ} (hMφ : 0 ≤ M_φ)
    (hΔφ_im : ∀ {φ s c : ℂ}, |φ.im| < δ_φ → s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
      |(φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c).im| ≤ M_φ)
    (hΔs_in : ∀ {φ s c : ℂ}, |φ.im| < δ_φ → s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
      s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c ∈ ball (s₀ : ℂ) (radQ R₀ 7))
    (hdet_ne : ∀ {φ s c : ℂ}, |φ.im| < δ_φ → s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
      detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c ≠ 0) :
    let Uφ : Set ℂ := {φ : ℂ | |φ.im| < δ_φ}
    let Us : Set ℂ := ball (s₀ : ℂ) (radQ R₀ 8)
    let Uc : Set ℂ := ball (c₀ : ℂ) (radQ R₀ 8)
    (∀ s ∈ Us, ∀ c ∈ Uc,
      DifferentiableOn ℂ (fun φ => remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Uφ ∧
      DifferentiableOn ℂ (fun φ => remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Uφ) ∧
    (∀ φ ∈ Uφ, ∀ c ∈ Uc,
      DifferentiableOn ℂ (fun s => remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Us ∧
      DifferentiableOn ℂ (fun s => remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Us) ∧
    (∀ φ ∈ Uφ, ∀ s ∈ Us,
      DifferentiableOn ℂ (fun c => remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Uc ∧
      DifferentiableOn ℂ (fun c => remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c) Uc) := by
  intro Uφ Us Uc
  have hUφ_open : IsOpen Uφ :=
    isOpen_Iio.preimage (continuous_abs.comp Complex.continuous_im)
  have hsub87 : radQ R₀ 8 ≤ radQ R₀ 7 := radQ_anti hR₀ (by omega)
  have hsub86 : radQ R₀ 8 ≤ radQ R₀ 6 := radQ_anti hR₀ (by omega)
  have hsub70 : radQ R₀ 7 ≤ R₀ := radQ_le_R₀ hR₀ 7
  have hsub80 : radQ R₀ 8 ≤ R₀ := radQ_le_R₀ hR₀ 8
  -- Universal helper: for any open U ⊆ ℂ and holomorphic (g₁, g₂, g₃) mapping U into Uφ × Us × Uc,
  -- remPhi and remS composed with (θ, g₁ z, g₂ z, g₃ z) are holomorphic on U!
  have hcomp_gen : ∀ {U : Set ℂ} (hU : IsOpen U) {g₁ g₂ g₃ : ℂ → ℂ}
      (hg₁ : DifferentiableOn ℂ g₁ U) (hg₂ : DifferentiableOn ℂ g₂ U) (hg₃ : DifferentiableOn ℂ g₃ U)
      (hm₁ : ∀ z ∈ U, g₁ z ∈ Uφ) (hm₂ : ∀ z ∈ U, g₂ z ∈ Us) (hm₃ : ∀ z ∈ U, g₃ z ∈ Uc),
      DifferentiableOn ℂ (fun z => remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U ∧
      DifferentiableOn ℂ (fun z => remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U := by
    intro U hU g₁ g₂ g₃ hg₁ hg₂ hg₃ hm₁ hm₂ hm₃
    have hw_eval_dθ : ∀ {rad' : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad' J) (hle : radQ R₀ 8 ≤ rad'),
        DifferentiableOn ℂ (fun z => F.eval (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => F.evalDTheta (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U := by
      intro rad' J F hle
      obtain ⟨r_θ, hr_θ, _, hcomp⟩ := wpoly_holo_strip F
      exact hcomp hU hδ.le (differentiableOn_const _) hg₁ hg₂ hg₃
        (fun z _ => by simp [hr_θ.le]) (fun z hz => (hm₁ z hz).le)
        (fun z hz => ball_subset_ball hle (hm₂ z hz)) (fun z hz => ball_subset_ball hle (hm₃ z hz))
    have hΔφ_d : DifferentiableOn ℂ (fun z => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hΔs_d : DifferentiableOn ℂ (fun z => deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hdθφ_d : DifferentiableOn ℂ (fun z => dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).2
    have hdφφ_d : DifferentiableOn ℂ (fun z => dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hdsφ_d : DifferentiableOn ℂ (fun z => dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub87).1
    have hdθs_d : DifferentiableOn ℂ (fun z => dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).2
    have hdφs_d : DifferentiableOn ℂ (fun z => dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hdss_d : DifferentiableOn ℂ (fun z => dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U :=
      DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub87).1
    have hBφ_d : DifferentiableOn ℂ (fun z => Bphi N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U := by
      have heq : (fun z => Bphi N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) =
          fun z => ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q).eval (θ : ℂ) (g₁ z) (g₂ z) (g₃ z) := by
        ext z; unfold Bphi; refine Finset.sum_congr rfl fun q _ => ?_
        exact (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).1.symm
      rw [heq]; exact DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hBs_d : DifferentiableOn ℂ (fun z => Bs N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U := by
      have heq : (fun z => Bs N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) =
          fun z => ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).As q).eval (θ : ℂ) (g₁ z) (g₂ z) (g₃ z) := by
        ext z; unfold Bs; refine Finset.sum_congr rfl fun q _ => ?_
        exact (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).2.symm
      rw [heq]; exact DifferentiableOn.fun_sum fun q _ => (hw_eval_dθ _ hsub86).1
    have hh_comp : DifferentiableOn ℂ (fun z => h.eval (θ : ℂ) (g₁ z + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z))
        (g₂ z + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) (g₃ z)) U := by
      obtain ⟨r_θ, hr_θ, _, hcomp⟩ := wpoly_holo_strip h
      exact (hcomp hU hMφ (differentiableOn_const _) (hg₁.add hΔφ_d) (hg₂.add hΔs_d) hg₃
        (fun z _ => by simp [hr_θ.le]) (fun z hz => hΔφ_im (hm₁ z hz) (hm₂ z hz) (hm₃ z hz))
        (fun z hz => ball_subset_ball hsub70 (hΔs_in (hm₁ z hz) (hm₂ z hz) (hm₃ z hz)))
        (fun z hz => ball_subset_ball hsub80 (hm₃ z hz))).1
    have hv_comp : DifferentiableOn ℂ (fun z => v₂.eval (θ : ℂ) (g₁ z + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z))
        (g₂ z + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) (g₃ z)) U := by
      obtain ⟨r_θ, hr_θ, _, hcomp⟩ := wpoly_holo_strip v₂
      exact (hcomp hU hMφ (differentiableOn_const _) (hg₁.add hΔφ_d) (hg₂.add hΔs_d) hg₃
        (fun z _ => by simp [hr_θ.le]) (fun z hz => hΔφ_im (hm₁ z hz) (hm₂ z hz) (hm₃ z hz))
        (fun z hz => ball_subset_ball hsub70 (hΔs_in (hm₁ z hz) (hm₂ z hz) (hm₃ z hz)))
        (fun z hz => ball_subset_ball hsub80 (hm₃ z hz))).1
    have hδφ_comp : DifferentiableOn ℂ (fun z => δφ (g₂ z + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z))) U :=
      hδφ_holo.comp (hg₂.add hΔs_d) fun z hz => hΔs_in (hm₁ z hz) (hm₂ z hz) (hm₃ z hz)
    have hdefPhi_d : DifferentiableOn ℂ (fun z => defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U := by
      unfold defPhi
      exact (((((differentiableOn_const _).add hg₂).add hΔs_d).sub hdθφ_d).sub
        (((differentiableOn_const _).add hdφφ_d).mul (((differentiableOn_const _).add hg₂).add hBφ_d))).sub
        (hdsφ_d.mul hBs_d)
    have hdefS_d : DifferentiableOn ℂ (fun z => defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U := by
      unfold defS
      exact (((hh_comp.add hv_comp).sub hdθs_d).sub
        (hdφs_d.mul (((differentiableOn_const _).add hg₂).add hBφ_d))).sub
        (((differentiableOn_const _).add hdss_d).mul hBs_d)
    have hdet_d : DifferentiableOn ℂ (fun z => detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (g₁ z) (g₂ z) (g₃ z)) U := by
      unfold detDW
      exact (((differentiableOn_const _).add hdφφ_d).mul ((differentiableOn_const _).add hdss_d)).sub (hdsφ_d.mul hdφs_d)
    constructor
    · unfold remPhi
      exact ((((differentiableOn_const _).add hdss_d).mul (hdefPhi_d.add hδφ_comp)).sub (hdsφ_d.mul hdefS_d)).div
        hdet_d fun z hz => hdet_ne (hm₁ z hz) (hm₂ z hz) (hm₃ z hz)
    · unfold remS
      exact ((hdφs_d.neg.mul (hdefPhi_d.add hδφ_comp)).add (((differentiableOn_const _).add hdφφ_d).mul hdefS_d)).div
        hdet_d fun z hz => hdet_ne (hm₁ z hz) (hm₂ z hz) (hm₃ z hz)
  refine ⟨fun s hs c hc => ?_, fun φ hφ c hc => ?_, fun φ hφ s hs => ?_⟩
  · exact hcomp_gen hUφ_open differentiableOn_id (differentiableOn_const _) (differentiableOn_const _)
      (fun _ hz => hz) (fun _ _ => hs) (fun _ _ => hc)
  · exact hcomp_gen isOpen_ball (differentiableOn_const _) differentiableOn_id (differentiableOn_const _)
      (fun _ _ => hφ) (fun _ hz => hz) (fun _ _ => hc)
  · exact hcomp_gen isOpen_ball (differentiableOn_const _) (differentiableOn_const _) differentiableOn_id
      (fun _ _ => hφ) (fun _ _ => hs) (fun _ hz => hz)

/-- Joint `ContDiffOn ℝ ⊤` smoothness in `(θ, x, s, c) ∈ Euc 4` of the real restrictions of
`deltaPhi`, `deltaS`, `remPhi`, `remS` on `ℝ × ℝ × Ioo (s₀ - radQ R₀ 8) (s₀ + radQ R₀ 8) × Ioo (c₀ - radQ R₀ 8) (c₀ + radQ R₀ 8)`
(whenever at real points `s + Δs ∈ ball s₀ (radQ R₀ 7)` and `detDW ≠ 0`)! -/
theorem joint_contDiffOn_avg_objects (δφ : ℂ → ℂ)
    (hδφ_holo : DifferentiableOn ℂ δφ (ball (s₀ : ℂ) (radQ R₀ 7)))
    (hΔs_real : ∀ θ x s c : ℝ,
      (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) → (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
      (s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7))
    (hdet_real : ∀ θ x s c : ℝ,
      (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) → (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
      detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ) ≠ 0) :
    let Dom : Set (EuclideanSpace ℝ (Fin 4)) :=
      {p | p.ofLp 2 ∈ Ioo (s₀ - radQ R₀ 8) (s₀ + radQ R₀ 8) ∧
           p.ofLp 3 ∈ Ioo (c₀ - radQ R₀ 8) (c₀ + radQ R₀ 8)}
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
      (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) Dom ∧
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
      (deltaS N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) Dom ∧
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
      (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) Dom ∧
    ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
      (remS N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) Dom := by
  intro Dom
  have hsub87 : radQ R₀ 8 ≤ radQ R₀ 7 := radQ_anti hR₀ (by omega)
  have hsub86 : radQ R₀ 8 ≤ radQ R₀ 6 := radQ_anti hR₀ (by omega)
  have hsub70 : radQ R₀ 7 ≤ R₀ := radQ_le_R₀ hR₀ 7
  have hsub80 : radQ R₀ 8 ≤ R₀ := radQ_le_R₀ hR₀ 8
  -- Collect a single common θ-strip width r_θ > 0 across all finite WPoly building blocks!
  let D := D6 N hs₀ hR₀ hR₀_le h v₂
  have hcommon_rθ : ∃ r_θ : ℝ, 0 < r_θ ∧
      (∀ M_φ ≥ 0, ∃ B : ℝ, 0 ≤ B ∧
        ∀ θ φ s c : ℂ, |θ.im| ≤ r_θ → |φ.im| ≤ M_φ →
          s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
          (∀ q ∈ Finset.Icc 1 6,
            ‖(D.Uφ q).eval θ φ s c‖ ≤ B ∧ ‖(D.Uφ q).evalDTheta θ φ s c‖ ≤ B ∧
            ‖(D.Uφ q).dPhi.eval θ φ s c‖ ≤ B ∧ ‖(dS67 hR₀ (D.Uφ q)).eval θ φ s c‖ ≤ B ∧
            ‖(D.Us q).eval θ φ s c‖ ≤ B ∧ ‖(D.Us q).evalDTheta θ φ s c‖ ≤ B ∧
            ‖(D.Us q).dPhi.eval θ φ s c‖ ≤ B ∧ ‖(dS67 hR₀ (D.Us q)).eval θ φ s c‖ ≤ B ∧
            ‖(D.Aφ q).eval θ φ s c‖ ≤ B ∧ ‖(D.As q).eval θ φ s c‖ ≤ B) ∧
          (∀ φ' s' : ℂ, |φ'.im| ≤ M_φ → s' ∈ ball (s₀ : ℂ) (radQ R₀ 7) →
            ‖h.eval θ φ' s' c‖ ≤ B ∧ ‖v₂.eval θ φ' s' c‖ ≤ B)) ∧
      (∀ {U : Set ℂ} (hU : IsOpen U) {M_φ : ℝ} (hMφ : 0 ≤ M_φ)
        {g₀ g₁ g₂ g₃ : ℂ → ℂ}
        (hg₀ : DifferentiableOn ℂ g₀ U) (hg₁ : DifferentiableOn ℂ g₁ U)
        (hg₂ : DifferentiableOn ℂ g₂ U) (hg₃ : DifferentiableOn ℂ g₃ U)
        (hm₀ : ∀ z ∈ U, |(g₀ z).im| ≤ r_θ) (hm₁ : ∀ z ∈ U, |(g₁ z).im| ≤ M_φ)
        (hm₂ : ∀ z ∈ U, g₂ z ∈ ball (s₀ : ℂ) (radQ R₀ 8)) (hm₃ : ∀ z ∈ U, g₃ z ∈ ball (c₀ : ℂ) (radQ R₀ 8)),
        (∀ q ∈ Finset.Icc 1 6,
          DifferentiableOn ℂ (fun z => (D.Uφ q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Uφ q).evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Uφ q).dPhi.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (dS67 hR₀ (D.Uφ q)).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).dPhi.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (dS67 hR₀ (D.Us q)).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Aφ q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.As q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U)) ∧
      (∀ {U : Set ℂ} (hU : IsOpen U) {M_φ : ℝ} (hMφ : 0 ≤ M_φ)
        {g₀ g₁ g₂ g₃ : ℂ → ℂ}
        (hg₀ : DifferentiableOn ℂ g₀ U) (hg₁ : DifferentiableOn ℂ g₁ U)
        (hg₂ : DifferentiableOn ℂ g₂ U) (hg₃ : DifferentiableOn ℂ g₃ U)
        (hm₀ : ∀ z ∈ U, |(g₀ z).im| ≤ r_θ) (hm₁ : ∀ z ∈ U, |(g₁ z).im| ≤ M_φ)
        (hm₂ : ∀ z ∈ U, g₂ z ∈ ball (s₀ : ℂ) (radQ R₀ 7)) (hm₃ : ∀ z ∈ U, g₃ z ∈ ball (c₀ : ℂ) (radQ R₀ 8)),
        DifferentiableOn ℂ (fun z => h.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => v₂.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U) := by
    -- Extract r_θ for each q ∈ Icc 1 6 and for h, v₂, then take the finite minimum!
    have hq_ex : ∀ q ∈ Finset.Icc 1 6, ∃ rq > 0,
        (∀ M_φ ≥ 0, ∃ Bq ≥ 0, ∀ θ φ s c : ℂ, |θ.im| ≤ rq → |φ.im| ≤ M_φ →
          s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
          ‖(D.Uφ q).eval θ φ s c‖ ≤ Bq ∧ ‖(D.Uφ q).evalDTheta θ φ s c‖ ≤ Bq ∧
          ‖(D.Uφ q).dPhi.eval θ φ s c‖ ≤ Bq ∧ ‖(dS67 hR₀ (D.Uφ q)).eval θ φ s c‖ ≤ Bq ∧
          ‖(D.Us q).eval θ φ s c‖ ≤ Bq ∧ ‖(D.Us q).evalDTheta θ φ s c‖ ≤ Bq ∧
          ‖(D.Us q).dPhi.eval θ φ s c‖ ≤ Bq ∧ ‖(dS67 hR₀ (D.Us q)).eval θ φ s c‖ ≤ Bq ∧
          ‖(D.Aφ q).eval θ φ s c‖ ≤ Bq ∧ ‖(D.As q).eval θ φ s c‖ ≤ Bq) ∧
        (∀ {U : Set ℂ} (hU : IsOpen U) {M_φ : ℝ} (hMφ : 0 ≤ M_φ) {g₀ g₁ g₂ g₃ : ℂ → ℂ},
          DifferentiableOn ℂ g₀ U → DifferentiableOn ℂ g₁ U → DifferentiableOn ℂ g₂ U → DifferentiableOn ℂ g₃ U →
          (∀ z ∈ U, |(g₀ z).im| ≤ rq) → (∀ z ∈ U, |(g₁ z).im| ≤ M_φ) →
          (∀ z ∈ U, g₂ z ∈ ball (s₀ : ℂ) (radQ R₀ 8)) → (∀ z ∈ U, g₃ z ∈ ball (c₀ : ℂ) (radQ R₀ 8)) →
          DifferentiableOn ℂ (fun z => (D.Uφ q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Uφ q).evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Uφ q).dPhi.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (dS67 hR₀ (D.Uφ q)).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).evalDTheta (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Us q).dPhi.eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (dS67 hR₀ (D.Us q)).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.Aφ q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
          DifferentiableOn ℂ (fun z => (D.As q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U) := by
      intro q _
      obtain ⟨r1, hr1, hb1, hc1⟩ := wpoly_holo_strip (D.Uφ q)
      obtain ⟨r2, hr2, hb2, hc2⟩ := wpoly_holo_strip (D.Uφ q).dPhi
      obtain ⟨r3, hr3, hb3, hc3⟩ := wpoly_holo_strip (dS67 hR₀ (D.Uφ q))
      obtain ⟨r4, hr4, hb4, hc4⟩ := wpoly_holo_strip (D.Us q)
      obtain ⟨r5, hr5, hb5, hc5⟩ := wpoly_holo_strip (D.Us q).dPhi
      obtain ⟨r6, hr6, hb6, hc6⟩ := wpoly_holo_strip (dS67 hR₀ (D.Us q))
      obtain ⟨r7, hr7, hb7, hc7⟩ := wpoly_holo_strip (D.Aφ q)
      obtain ⟨r8, hr8, hb8, hc8⟩ := wpoly_holo_strip (D.As q)
      let rq := min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) (min r7 r8))
      have hrq : 0 < rq := by dsimp only [rq]; positivity
      have hl1 : rq ≤ r1 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have hl2 : rq ≤ r2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have hl3 : rq ≤ r3 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hl4 : rq ≤ r4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hl5 : rq ≤ r5 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have hl6 : rq ≤ r6 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have hl7 : rq ≤ r7 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hl8 : rq ≤ r8 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      refine ⟨rq, hrq, ?_, ?_⟩
      · intro M_φ hMφ
        obtain ⟨B1, hB1, h1⟩ := hb1 M_φ hMφ; obtain ⟨B2, hB2, h2⟩ := hb2 M_φ hMφ
        obtain ⟨B3, hB3, h3⟩ := hb3 M_φ hMφ; obtain ⟨B4, hB4, h4⟩ := hb4 M_φ hMφ
        obtain ⟨B5, hB5, h5⟩ := hb5 M_φ hMφ; obtain ⟨B6, hB6, h6⟩ := hb6 M_φ hMφ
        obtain ⟨B7, hB7, h7⟩ := hb7 M_φ hMφ; obtain ⟨B8, hB8, h8⟩ := hb8 M_φ hMφ
        refine ⟨B1 + B2 + B3 + B4 + B5 + B6 + B7 + B8, by positivity, fun θ φ s c hθ hφ hs hc => ?_⟩
        have hs6 := ball_subset_ball hsub86 hs; have hc6 := ball_subset_ball hsub86 hc
        have hs7 := ball_subset_ball hsub87 hs; have hc7 := ball_subset_ball hsub87 hc
        have e1 := h1 θ φ s c (hθ.trans hl1) hφ hs6 hc6
        have e2 := h2 θ φ s c (hθ.trans hl2) hφ hs6 hc6
        have e3 := h3 θ φ s c (hθ.trans hl3) hφ hs7 hc7
        have e4 := h4 θ φ s c (hθ.trans hl4) hφ hs6 hc6
        have e5 := h5 θ φ s c (hθ.trans hl5) hφ hs6 hc6
        have e6 := h6 θ φ s c (hθ.trans hl6) hφ hs7 hc7
        have e7 := h7 θ φ s c (hθ.trans hl7) hφ hs6 hc6
        have e8 := h8 θ φ s c (hθ.trans hl8) hφ hs6 hc6
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
                by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · intro U hU M_φ hMφ g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃
        have hm26 := fun z hz => ball_subset_ball hsub86 (hm₂ z hz)
        have hm36 := fun z hz => ball_subset_ball hsub86 (hm₃ z hz)
        have hm27 := fun z hz => ball_subset_ball hsub87 (hm₂ z hz)
        have hm37 := fun z hz => ball_subset_ball hsub87 (hm₃ z hz)
        exact ⟨(hc1 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl1) hm₁ hm26 hm36).1,
               (hc1 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl1) hm₁ hm26 hm36).2,
               (hc2 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl2) hm₁ hm26 hm36).1,
               (hc3 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl3) hm₁ hm27 hm37).1,
               (hc4 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl4) hm₁ hm26 hm36).1,
               (hc4 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl4) hm₁ hm26 hm36).2,
               (hc5 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl5) hm₁ hm26 hm36).1,
               (hc6 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl6) hm₁ hm27 hm37).1,
               (hc7 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl7) hm₁ hm26 hm36).1,
               (hc8 hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans hl8) hm₁ hm26 hm36).1⟩
    choose rq hrq hbq hcq using hq_ex
    obtain ⟨rh, hrh, hbh, hch⟩ := wpoly_holo_strip h
    obtain ⟨rv, hrv, hbv, hcv⟩ := wpoly_holo_strip v₂
    have hne : (Finset.Icc 1 6).Nonempty := ⟨1, by decide⟩
    let r_min_q := (Finset.Icc 1 6).inf' hne (fun q => if hq : q ∈ Finset.Icc 1 6 then rq q hq else 1)
    have hr_min_q_pos : 0 < r_min_q := by
      rw [Finset.lt_inf'_iff]; intro q hq; simp only [hq, ↓reduceDIte]; exact hrq q hq
    let r_θ := min r_min_q (min rh rv)
    have hr_θ : 0 < r_θ := lt_min hr_min_q_pos (lt_min hrh hrv)
    have hle_q : ∀ q (hq : q ∈ Finset.Icc 1 6), r_θ ≤ rq q hq := fun q hq =>
      (min_le_left _ _).trans (by
        have := Finset.inf'_le (f := fun q => if hq : q ∈ Finset.Icc 1 6 then rq q hq else 1) hq
        simpa only [hq, ↓reduceDIte] using this)
    refine ⟨r_θ, hr_θ, ?_, ?_, ?_⟩
    · intro M_φ hMφ
      choose Bq hBq_nn hBq using fun q (hq : q ∈ Finset.Icc 1 6) => hbq q hq M_φ hMφ
      obtain ⟨Bh, hBh_nn, hBh⟩ := hbh M_φ hMφ
      obtain ⟨Bv, hBv_nn, hBv⟩ := hbv M_φ hMφ
      let B := (∑ q ∈ (Finset.Icc 1 6).attach, Bq q.1 q.2) + Bh + Bv
      have hB_nn : 0 ≤ B := add_nonneg (add_nonneg (Finset.sum_nonneg fun q _ => hBq_nn q.1 q.2) hBh_nn) hBv_nn
      refine ⟨B, hB_nn, fun θ φ s c hθ hφ hs hc => ⟨fun q hq => ?_, fun φ' s' hφ' hs' => ?_⟩⟩
      · have hBq_le : Bq q hq ≤ B := by
          have h1 : Bq q hq ≤ ∑ x ∈ (Finset.Icc 1 6).attach, Bq x.1 x.2 :=
            Finset.single_le_sum (f := fun x : {x // x ∈ Finset.Icc 1 6} => Bq x.1 x.2)
              (fun x _ => hBq_nn x.1 x.2) (Finset.mem_attach _ ⟨q, hq⟩)
          dsimp only [B]; linarith
        have e := hBq q hq θ φ s c (hθ.trans (hle_q q hq)) hφ hs hc
        exact ⟨e.1.trans hBq_le, e.2.1.trans hBq_le, e.2.2.1.trans hBq_le, e.2.2.2.1.trans hBq_le,
               e.2.2.2.2.1.trans hBq_le, e.2.2.2.2.2.1.trans hBq_le, e.2.2.2.2.2.2.1.trans hBq_le,
               e.2.2.2.2.2.2.2.1.trans hBq_le, e.2.2.2.2.2.2.2.2.1.trans hBq_le, e.2.2.2.2.2.2.2.2.2.trans hBq_le⟩
      · have hBh_le : Bh ≤ B := by
          have := Finset.sum_nonneg (s := (Finset.Icc 1 6).attach) fun x _ => hBq_nn x.1 x.2
          dsimp only [B]; linarith
        have hBv_le : Bv ≤ B := by
          have := Finset.sum_nonneg (s := (Finset.Icc 1 6).attach) fun x _ => hBq_nn x.1 x.2
          dsimp only [B]; linarith
        exact ⟨((hBh θ φ' s' c (hθ.trans ((min_le_right _ _).trans (min_le_left _ _))) hφ'
                 (ball_subset_ball hsub70 hs') (ball_subset_ball hsub80 hc)).1).trans hBh_le,
               ((hBv θ φ' s' c (hθ.trans ((min_le_right _ _).trans (min_le_right _ _))) hφ'
                 (ball_subset_ball hsub70 hs') (ball_subset_ball hsub80 hc)).1).trans hBv_le⟩
    · intro U hU M_φ hMφ g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃ q hq
      exact hcq q hq hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans (hle_q q hq)) hm₁ hm₂ hm₃
    · intro U hU M_φ hMφ g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃
      exact ⟨(hch hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans ((min_le_right _ _).trans (min_le_left _ _)))
               hm₁ (fun z hz => ball_subset_ball hsub70 (hm₂ z hz)) (fun z hz => ball_subset_ball hsub80 (hm₃ z hz))).1,
             (hcv hU hMφ hg₀ hg₁ hg₂ hg₃ (fun z hz => (hm₀ z hz).trans ((min_le_right _ _).trans (min_le_right _ _)))
               hm₁ (fun z hz => ball_subset_ball hsub70 (hm₂ z hz)) (fun z hz => ball_subset_ball hsub80 (hm₃ z hz))).1⟩
  obtain ⟨r_θ, hr_θ, hbd_all, hholo_q, hholo_hv⟩ := hcommon_rθ
  -- Prove ContDiffAt at every p₀ ∈ Dom!
  have hat : ∀ p₀ ∈ Dom,
      ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ ∧
      ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (deltaS N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ ∧
      ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ ∧
      ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (remS N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ := by
    intro p₀ hp₀
    rcases hp₀ with ⟨hp2, hp3⟩
    have hs_mem : (p₀.ofLp 2 : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
    have hc_mem : (p₀.ofLp 3 : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp3.1], by linarith [hp3.2]⟩
    set r_loc : ℝ := min (min r_θ 1) (min (radQ R₀ 8 - dist (p₀.ofLp 2 : ℂ) (s₀ : ℂ))
      (radQ R₀ 8 - dist (p₀.ofLp 3 : ℂ) (c₀ : ℂ)))
    have hr_loc : 0 < r_loc := lt_min (lt_min hr_θ one_pos)
      (lt_min (sub_pos.mpr (mem_ball.mp hs_mem)) (sub_pos.mpr (mem_ball.mp hc_mem)))
    have hball_im0 : ∀ w ∈ ball (p₀.ofLp 0 : ℂ) r_loc, |w.im| ≤ r_θ := fun w hw => by
      have h1 : ‖w - (p₀.ofLp 0 : ℂ)‖ < r_loc := by simpa [mem_ball, dist_eq_norm] using hw
      have h2 : |w.im| ≤ ‖w - (p₀.ofLp 0 : ℂ)‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - (p₀.ofLp 0 : ℂ))
      exact h2.trans (h1.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hball_im1 : ∀ w ∈ ball (p₀.ofLp 1 : ℂ) r_loc, |w.im| ≤ 1 := fun w hw => by
      have h1 : ‖w - (p₀.ofLp 1 : ℂ)‖ < r_loc := by simpa [mem_ball, dist_eq_norm] using hw
      have h2 : |w.im| ≤ ‖w - (p₀.ofLp 1 : ℂ)‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - (p₀.ofLp 1 : ℂ))
      exact h2.trans (h1.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hball_s : ball (p₀.ofLp 2 : ℂ) r_loc ⊆ ball (s₀ : ℂ) (radQ R₀ 8) := fun w hw => by
      rw [mem_ball] at hw ⊢
      have hle : r_loc ≤ radQ R₀ 8 - dist (p₀.ofLp 2 : ℂ) (s₀ : ℂ) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [dist_triangle w (p₀.ofLp 2 : ℂ) (s₀ : ℂ)]
    have hball_c : ball (p₀.ofLp 3 : ℂ) r_loc ⊆ ball (c₀ : ℂ) (radQ R₀ 8) := fun w hw => by
      rw [mem_ball] at hw ⊢
      have hle : r_loc ≤ radQ R₀ 8 - dist (p₀.ofLp 3 : ℂ) (c₀ : ℂ) :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith [dist_triangle w (p₀.ofLp 3 : ℂ) (c₀ : ℂ)]
    obtain ⟨B1, hB1_nn, hB1⟩ := hbd_all 1 zero_le_one
    -- 4D holomorphicity helper for any of the 10 building blocks on ball(p₀, r_loc)^4!
    have hholo_sum : ∀ {U : Set ℂ} (hU : IsOpen U) {g₀ g₁ g₂ g₃ : ℂ → ℂ},
        DifferentiableOn ℂ g₀ U → DifferentiableOn ℂ g₁ U → DifferentiableOn ℂ g₂ U → DifferentiableOn ℂ g₃ U →
        (∀ z ∈ U, g₀ z ∈ ball (p₀.ofLp 0 : ℂ) r_loc) → (∀ z ∈ U, g₁ z ∈ ball (p₀.ofLp 1 : ℂ) r_loc) →
        (∀ z ∈ U, g₂ z ∈ ball (p₀.ofLp 2 : ℂ) r_loc) → (∀ z ∈ U, g₃ z ∈ ball (p₀.ofLp 3 : ℂ) r_loc) →
        DifferentiableOn ℂ (fun z => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => deltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => Bphi N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => Bs N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => detDW N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U := by
      intro U hU g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃
      have hq := hholo_q hU zero_le_one hg₀ hg₁ hg₂ hg₃
        (fun z hz => hball_im0 _ (hm₀ z hz)) (fun z hz => hball_im1 _ (hm₁ z hz))
        (fun z hz => hball_s (hm₂ z hz)) (fun z hz => hball_c (hm₃ z hz))
      have h1 : DifferentiableOn ℂ (fun z => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').1
      have h2 : DifferentiableOn ℂ (fun z => deltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.1
      have h3 : DifferentiableOn ℂ (fun z => dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.1
      have h4 : DifferentiableOn ℂ (fun z => dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.1
      have h5 : DifferentiableOn ℂ (fun z => dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.1
      have h6 : DifferentiableOn ℂ (fun z => dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.2.1
      have h7 : DifferentiableOn ℂ (fun z => dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.2.2.1
      have h8 : DifferentiableOn ℂ (fun z => dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U :=
        DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.2.2.2.1
      have h9 : DifferentiableOn ℂ (fun z => Bphi N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U := by
        have heq : (fun z => Bphi N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) =
            fun z => ∑ q ∈ Finset.Icc 1 6, (D.Aφ q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z) := by
          ext z; unfold Bphi; refine Finset.sum_congr rfl fun q _ => ?_
          exact (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).1.symm
        rw [heq]; exact DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.2.2.2.2.1
      have h10 : DifferentiableOn ℂ (fun z => Bs N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) U := by
        have heq : (fun z => Bs N hs₀ hR₀ hR₀_le h v₂ (g₂ z) (g₃ z)) =
            fun z => ∑ q ∈ Finset.Icc 1 6, (D.As q).eval (g₀ z) (g₁ z) (g₂ z) (g₃ z) := by
          ext z; unfold Bs; refine Finset.sum_congr rfl fun q _ => ?_
          exact (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).2.symm
        rw [heq]; exact DifferentiableOn.fun_sum fun q hq' => (hq q hq').2.2.2.2.2.2.2.2.2
      have h11 : DifferentiableOn ℂ (fun z => detDW N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U := by
        unfold detDW
        exact (((differentiableOn_const _).add h4).mul ((differentiableOn_const _).add h8)).sub (h5.mul h7)
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    -- Bounds for deltaPhi, deltaS, detDW on ball(p₀, r_loc)^4
    have hbd_blocks : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r_loc, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r_loc,
        ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r_loc, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r_loc,
        ‖deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dθDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dφDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖dsDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖Bs N hs₀ hR₀ hR₀_le h v₂ w₂ w₃‖ ≤ 6 * B1 ∧
        ‖detDW N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ (1 + 6 * B1) ^ 2 + (6 * B1) ^ 2 := by
      intro w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃
      have e := (hB1 w₀ w₁ w₂ w₃ (hball_im0 w₀ hw₀) (hball_im1 w₁ hw₁) (hball_s hw₂) (hball_c hw₃)).1
      have hsum6 : ∀ f : ℕ → ℂ, (∀ q ∈ Finset.Icc 1 6, ‖f q‖ ≤ B1) → ‖∑ q ∈ Finset.Icc 1 6, f q‖ ≤ 6 * B1 :=
        fun f hf => (norm_sum_le _ _).trans <| (Finset.sum_le_sum hf).trans_eq (by
          rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring)
      have h1 := hsum6 _ fun q hq => (e q hq).1
      have h2 := hsum6 _ fun q hq => (e q hq).2.2.2.2.1
      have h3 := hsum6 _ fun q hq => (e q hq).2.1
      have h4 := hsum6 _ fun q hq => (e q hq).2.2.1
      have h5 := hsum6 _ fun q hq => (e q hq).2.2.2.1
      have h6 := hsum6 _ fun q hq => (e q hq).2.2.2.2.2.1
      have h7 := hsum6 _ fun q hq => (e q hq).2.2.2.2.2.2.1
      have h8 := hsum6 _ fun q hq => (e q hq).2.2.2.2.2.2.2.1
      have h9 : ‖Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃‖ ≤ 6 * B1 :=
        hsum6 _ fun q hq => by
          rw [← (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q w₀ w₁ w₂ w₃).1]
          exact (e q hq).2.2.2.2.2.2.2.2.1
      have h10 : ‖Bs N hs₀ hR₀ hR₀_le h v₂ w₂ w₃‖ ≤ 6 * B1 :=
        hsum6 _ fun q hq => by
          rw [← (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q w₀ w₁ w₂ w₃).2]
          exact (e q hq).2.2.2.2.2.2.2.2.2
      have h11 : ‖detDW N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ (1 + 6 * B1) ^ 2 + (6 * B1) ^ 2 := by
        unfold detDW
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have ha : ‖1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 1 + 6 * B1 :=
          (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl h4)
        have hb : ‖1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 1 + 6 * B1 :=
          (norm_add_le _ _).trans (by rw [norm_one]; exact add_le_add le_rfl h8)
        calc _ ≤ (1 + 6 * B1) * (1 + 6 * B1) + (6 * B1) * (6 * B1) :=
              add_le_add (mul_le_mul ha hb (norm_nonneg _) (by positivity))
                (mul_le_mul h5 h7 (norm_nonneg _) (by positivity))
          _ = (1 + 6 * B1) ^ 2 + (6 * B1) ^ 2 := by ring
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    -- Immediately get ContDiffAt for deltaPhi and deltaS!
    have hcd_Δφ : ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ :=
      holo_polydisc4_real_contDiffAt hr_loc hr_loc hr_loc hr_loc (by positivity)
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hbd_blocks w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).1)
    have hcd_Δs : ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (deltaS N hs₀ hR₀ hR₀_le h v₂ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ :=
      holo_polydisc4_real_contDiffAt hr_loc hr_loc hr_loc hr_loc (by positivity)
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hbd_blocks w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).2.1)
    -- By joint continuity of deltaS and detDW at p₀, find r_rem ≤ r_loc where s + Δs ∈ ball s₀ (radQ R₀ 7)
    -- and ‖detDW‖ ≥ ‖detDW(p₀)‖ / 2 > 0!
    have hcont_Δs : ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ =>
        p.2.2.1 + deltaS N hs₀ hR₀ hR₀_le h v₂ p.1 p.2.1 p.2.2.1 p.2.2.2)
        ((p₀.ofLp 0 : ℂ), (p₀.ofLp 1 : ℂ), (p₀.ofLp 2 : ℂ), (p₀.ofLp 3 : ℂ)) := by
      have h1 : ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ => p.2.2.1)
          ((p₀.ofLp 0 : ℂ), (p₀.ofLp 1 : ℂ), (p₀.ofLp 2 : ℂ), (p₀.ofLp 3 : ℂ)) :=
        (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt
      have h2 := continuousAt_of_separately_holo4 hr_loc hr_loc hr_loc hr_loc (by positivity)
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).2.1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hbd_blocks w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).2.1)
      exact h1.add h2
    have hcont_det : ContinuousAt (fun p : ℂ × ℂ × ℂ × ℂ =>
        detDW N hs₀ hR₀ hR₀_le h v₂ p.1 p.2.1 p.2.2.1 p.2.2.2)
        ((p₀.ofLp 0 : ℂ), (p₀.ofLp 1 : ℂ), (p₀.ofLp 2 : ℂ), (p₀.ofLp 3 : ℂ)) :=
      continuousAt_of_separately_holo4 hr_loc hr_loc hr_loc hr_loc (by positivity)
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.2.2.2.2.2.2.2.2.2)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).2.2.2.2.2.2.2.2.2.2)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).2.2.2.2.2.2.2.2.2.2)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hholo_sum isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).2.2.2.2.2.2.2.2.2.2)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hbd_blocks w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).2.2.2.2.2.2.2.2.2.2)
    have hΔs0 : (p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3) ∈
        ball (s₀ : ℂ) (radQ R₀ 7) := hΔs_real (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3) hs_mem hc_mem
    have hdet0_pos : 0 < ‖detDW N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3)‖ :=
      norm_pos_iff.mpr (hdet_real (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3) hs_mem hc_mem)
    set det0 := ‖detDW N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3)‖
    -- Also δφ is continuous on ball s₀ (radQ R₀ 7), hence bounded on a small ball around s₀ + Δs₀!
    obtain ⟨ρ_s, hρ_s_pos, hρ_s_sub⟩ := Metric.isOpen_iff.mp isOpen_ball _ hΔs0
    have hδφ_cont : ContinuousAt δφ ((p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3)) :=
      (hδφ_holo.continuousOn).continuousAt (isOpen_ball.mem_nhds hΔs0)
    obtain ⟨ρ_δ, hρ_δ_pos, hρ_δ_bd⟩ := Metric.continuousAt_iff.mp hδφ_cont 1 one_pos
    set ρ_tgt : ℝ := min ρ_s ρ_δ
    have hρ_tgt_pos : 0 < ρ_tgt := lt_min hρ_s_pos hρ_δ_pos
    obtain ⟨r_a, hr_a, h_a⟩ := Metric.continuousAt_iff.mp hcont_Δs ρ_tgt hρ_tgt_pos
    obtain ⟨r_b, hr_b, h_b⟩ := Metric.continuousAt_iff.mp hcont_det (det0 / 2) (half_pos hdet0_pos)
    set r_rem : ℝ := min r_loc (min r_a r_b)
    have hr_rem : 0 < r_rem := lt_min hr_loc (lt_min hr_a hr_b)
    have hsub_rem_loc : r_rem ≤ r_loc := min_le_left _ _
    have hrem_props : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r_rem, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r_rem,
        ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r_rem, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r_rem,
        (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ ∈ ball (s₀ : ℂ) (radQ R₀ 7)) ∧
        ‖δφ (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)‖ ≤
          ‖δφ ((p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3))‖ + 1 ∧
        det0 / 2 ≤ ‖detDW N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ := by
      intro w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃
      have hdist_p : dist (w₀, w₁, w₂, w₃) ((p₀.ofLp 0 : ℂ), (p₀.ofLp 1 : ℂ), (p₀.ofLp 2 : ℂ), (p₀.ofLp 3 : ℂ)) < r_rem := by
        simp only [Prod.dist_eq, max_lt_iff]
        exact ⟨mem_ball.mp hw₀, mem_ball.mp hw₁, mem_ball.mp hw₂, mem_ball.mp hw₃⟩
      have ha_lt := h_a (lt_of_lt_of_le hdist_p ((min_le_right _ _).trans (min_le_left _ _)))
      have hb_lt := h_b (lt_of_lt_of_le hdist_p ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨hρ_s_sub (mem_ball.mpr (lt_of_lt_of_le ha_lt (min_le_left _ _))), ?_, ?_⟩
      · have h1 := hρ_δ_bd (lt_of_lt_of_le ha_lt (min_le_right _ _))
        rw [dist_eq_norm] at h1
        have := norm_add_le (δφ (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) -
          δφ ((p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3)))
          (δφ ((p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3)))
        simp only [sub_add_cancel] at this; linarith
      · rw [dist_eq_norm] at hb_lt
        have htri := norm_sub_norm_le
          (detDW N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3))
          (detDW N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
        rw [norm_sub_rev] at htri
        dsimp only [det0] at *; linarith
    -- Separate holomorphicity & uniform bound of remPhi, remS on ball(p₀, r_rem)^4
    let M_φ' : ℝ := 1 + 6 * B1
    have hMφ'_nn : 0 ≤ M_φ' := by dsimp only [M_φ']; positivity
    obtain ⟨B2, hB2_nn, hB2⟩ := hbd_all M_φ' hMφ'_nn
    have hrem_holo_comp : ∀ {U : Set ℂ} (hU : IsOpen U) {g₀ g₁ g₂ g₃ : ℂ → ℂ},
        DifferentiableOn ℂ g₀ U → DifferentiableOn ℂ g₁ U → DifferentiableOn ℂ g₂ U → DifferentiableOn ℂ g₃ U →
        (∀ z ∈ U, g₀ z ∈ ball (p₀.ofLp 0 : ℂ) r_rem) → (∀ z ∈ U, g₁ z ∈ ball (p₀.ofLp 1 : ℂ) r_rem) →
        (∀ z ∈ U, g₂ z ∈ ball (p₀.ofLp 2 : ℂ) r_rem) → (∀ z ∈ U, g₃ z ∈ ball (p₀.ofLp 3 : ℂ) r_rem) →
        DifferentiableOn ℂ (fun z => remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U ∧
        DifferentiableOn ℂ (fun z => remS N hs₀ hR₀ hR₀_le h v₂ δφ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U := by
      intro U hU g₀ g₁ g₂ g₃ hg₀ hg₁ hg₂ hg₃ hm₀ hm₁ hm₂ hm₃
      have hm0' := fun z hz => ball_subset_ball hsub_rem_loc (hm₀ z hz)
      have hm1' := fun z hz => ball_subset_ball hsub_rem_loc (hm₁ z hz)
      have hm2' := fun z hz => ball_subset_ball hsub_rem_loc (hm₂ z hz)
      have hm3' := fun z hz => ball_subset_ball hsub_rem_loc (hm₃ z hz)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
        hholo_sum hU hg₀ hg₁ hg₂ hg₃ hm0' hm1' hm2' hm3'
      have hhv := hholo_hv hU hMφ'_nn hg₀ (hg₁.add h1) (hg₂.add h2) hg₃
        (fun z hz => hball_im0 _ (hm0' z hz))
        (fun z hz => by
          have hi1 := hball_im1 _ (hm1' z hz)
          have hi2 := (Complex.abs_im_le_norm _).trans (hbd_blocks _ (hm0' z hz) _ (hm1' z hz) _ (hm2' z hz) _ (hm3' z hz)).1
          simp only [Pi.add_apply, Complex.add_im]
          exact (abs_add_le _ _).trans (by dsimp only [M_φ']; linarith))
        (fun z hz => (hrem_props _ (hm₀ z hz) _ (hm₁ z hz) _ (hm₂ z hz) _ (hm₃ z hz)).1)
        (fun z hz => hball_c (hm3' z hz))
      have hδφ_d : DifferentiableOn ℂ (fun z => δφ (g₂ z + deltaS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z))) U :=
        hδφ_holo.comp (hg₂.add h2) fun z hz => (hrem_props _ (hm₀ z hz) _ (hm₁ z hz) _ (hm₂ z hz) _ (hm₃ z hz)).1
      have hdefPhi_d : DifferentiableOn ℂ (fun z => defPhi N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U := by
        unfold defPhi
        exact (((((differentiableOn_const _).add hg₂).add h2).sub h3).sub
          (((differentiableOn_const _).add h4).mul (((differentiableOn_const _).add hg₂).add h9))).sub (h5.mul h10)
      have hdefS_d : DifferentiableOn ℂ (fun z => defS N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z)) U := by
        unfold defS
        exact (((hhv.1.add hhv.2).sub h6).sub (h7.mul (((differentiableOn_const _).add hg₂).add h9))).sub
          (((differentiableOn_const _).add h8).mul h10)
      have hdet_ne : ∀ z ∈ U, detDW N hs₀ hR₀ hR₀_le h v₂ (g₀ z) (g₁ z) (g₂ z) (g₃ z) ≠ 0 := fun z hz => by
        have hlb := (hrem_props _ (hm₀ z hz) _ (hm₁ z hz) _ (hm₂ z hz) _ (hm₃ z hz)).2.2
        intro h0; rw [h0, norm_zero] at hlb; linarith
      exact ⟨((((differentiableOn_const _).add h8).mul (hdefPhi_d.add hδφ_d)).sub (h5.mul hdefS_d)).div h11 hdet_ne,
             ((h7.neg.mul (hdefPhi_d.add hδφ_d)).add (((differentiableOn_const _).add h4).mul hdefS_d)).div h11 hdet_ne⟩
    -- Uniform bound M_rem for remPhi, remS on ball(p₀, r_rem)^4
    let S_bd : ℝ := 2 * (N : ℝ) + |s₀| + radQ R₀ 8
    let D_δφ : ℝ := ‖δφ ((p₀.ofLp 2 : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (p₀.ofLp 0) (p₀.ofLp 1) (p₀.ofLp 2) (p₀.ofLp 3))‖ + 1
    let M_dPhi : ℝ := (S_bd + 6 * B1) + 6 * B1 + (1 + 6 * B1) * (S_bd + 6 * B1) + (6 * B1) * (6 * B1)
    let M_dS : ℝ := (B2 + B2) + 6 * B1 + (6 * B1) * (S_bd + 6 * B1) + (1 + 6 * B1) * (6 * B1)
    let M_rem : ℝ := ((1 + 6 * B1) * (M_dPhi + D_δφ + M_dS)) / (det0 / 2)
    have hS_nn : 0 ≤ S_bd := by dsimp only [S_bd]; have := radQ_pos hR₀ (show 8 ≤ 11 by omega); positivity
    have hMdPhi_nn : 0 ≤ M_dPhi + D_δφ := by dsimp only [M_dPhi, D_δφ]; positivity
    have hMdS_nn : 0 ≤ M_dS := by dsimp only [M_dS]; positivity
    have hM_rem_nn : 0 ≤ M_rem := by dsimp only [M_rem]; positivity
    have hrem_bd : ∀ w₀ ∈ ball (p₀.ofLp 0 : ℂ) r_rem, ∀ w₁ ∈ ball (p₀.ofLp 1 : ℂ) r_rem,
        ∀ w₂ ∈ ball (p₀.ofLp 2 : ℂ) r_rem, ∀ w₃ ∈ ball (p₀.ofLp 3 : ℂ) r_rem,
        ‖remPhi N hs₀ hR₀ hR₀_le h v₂ δφ w₀ w₁ w₂ w₃‖ ≤ M_rem ∧
        ‖remS N hs₀ hR₀ hR₀_le h v₂ δφ w₀ w₁ w₂ w₃‖ ≤ M_rem := by
      intro w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃
      have hw0' := ball_subset_ball hsub_rem_loc hw₀; have hw1' := ball_subset_ball hsub_rem_loc hw₁
      have hw2' := ball_subset_ball hsub_rem_loc hw₂; have hw3' := ball_subset_ball hsub_rem_loc hw₃
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ := hbd_blocks w₀ hw0' w₁ hw1' w₂ hw2' w₃ hw3'
      obtain ⟨hΔs_in, hδφ_le, hdet_lb⟩ := hrem_props w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃
      have h2Ns : ‖2 * (N : ℂ) + w₂‖ ≤ S_bd := by
        have hw2_le : ‖w₂‖ ≤ |s₀| + radQ R₀ 8 := by
          have h1' : ‖w₂ - (s₀ : ℂ)‖ < radQ R₀ 8 := by simpa [mem_ball, dist_eq_norm] using hball_s hw2'
          have h2' := norm_add_le (w₂ - (s₀ : ℂ)) (s₀ : ℂ)
          simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2'; linarith
        calc ‖2 * (N : ℂ) + w₂‖ ≤ ‖2 * (N : ℂ)‖ + ‖w₂‖ := norm_add_le _ _
          _ = 2 * (N : ℝ) + ‖w₂‖ := by rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
          _ ≤ S_bd := by dsimp only [S_bd]; linarith
      have h1p4 : ‖1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 1 + 6 * B1 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h1p8 : ‖1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ 1 + 6 * B1 :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      have h2NsB : ‖2 * (N : ℂ) + w₂ + Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃‖ ≤ S_bd + 6 * B1 :=
        (norm_add_le _ _).trans (add_le_add h2Ns h9)
      have hdPhi_bd : ‖defPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ M_dPhi := by
        unfold defPhi
        have ht1 := norm_sub_le ((2 * (N : ℂ) + w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) -
          dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ -
          (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) * (2 * (N : ℂ) + w₂ + Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃))
          (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ * Bs N hs₀ hR₀ hR₀_le h v₂ w₂ w₃)
        have ht2 := norm_sub_le ((2 * (N : ℂ) + w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) -
          dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          ((1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) * (2 * (N : ℂ) + w₂ + Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃))
        have ht3 := norm_sub_le (2 * (N : ℂ) + w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
        have ht4 := norm_add_le (2 * (N : ℂ) + w₂) (deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
        rw [norm_mul] at ht1 ht2
        have hp1 := mul_le_mul h1p4 h2NsB (norm_nonneg _) (by positivity)
        have hp2 := mul_le_mul h5 h10 (norm_nonneg _) (by positivity)
        dsimp only [M_dPhi]; linarith
      have hhv_bd := (hB2 w₀ w₁ w₂ w₃ (hball_im0 w₀ hw0')
        ((hball_im1 w₁ hw1').trans (by dsimp only [M_φ']; linarith)) (hball_s hw2') (hball_c hw3')).2
        (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
        (by rw [Complex.add_im]; exact (abs_add_le _ _).trans (by
          have := (Complex.abs_im_le_norm _).trans h1; have := hball_im1 w₁ hw1'; dsimp only [M_φ']; linarith))
        hΔs_in
      have hdS_bd : ‖defS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤ M_dS := by
        unfold defS
        have ht1 := norm_sub_le (h.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃ +
          v₂.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃ -
          dθDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ -
          dφDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ * (2 * (N : ℂ) + w₂ + Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃))
          ((1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) * Bs N hs₀ hR₀ hR₀_le h v₂ w₂ w₃)
        have ht2 := norm_sub_le (h.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃ +
          v₂.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃ -
          dθDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ * (2 * (N : ℂ) + w₂ + Bphi N hs₀ hR₀ hR₀_le h v₂ w₂ w₃))
        have ht3 := norm_sub_le (h.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃ +
          v₂.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃)
          (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
        have ht4 := norm_add_le (h.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃)
          (v₂.eval w₀ (w₁ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)
          (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) w₃)
        rw [norm_mul] at ht1 ht2
        have hp1 := mul_le_mul h7 h2NsB (norm_nonneg _) (by positivity)
        have hp2 := mul_le_mul h1p8 h10 (norm_nonneg _) (by positivity)
        dsimp only [M_dS]; linarith [hhv_bd.1, hhv_bd.2]
      have hdPhi_δ : ‖defPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ +
          δφ (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)‖ ≤ M_dPhi + D_δφ :=
        (norm_add_le _ _).trans (add_le_add hdPhi_bd hδφ_le)
      constructor
      · unfold remPhi; rw [norm_div]
        have hnum : ‖(1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) *
            (defPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ + δφ (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)) -
          dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ * defS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤
            (1 + 6 * B1) * (M_dPhi + D_δφ + M_dS) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have ha := mul_le_mul h1p8 hdPhi_δ (norm_nonneg _) (by positivity)
          have hb := mul_le_mul (h5.trans (by linarith : 6 * B1 ≤ 1 + 6 * B1)) hdS_bd (norm_nonneg _) (by positivity)
          linarith
        exact div_le_div₀ (by positivity) hnum (half_pos hdet0_pos) hdet_lb
      · unfold remS; rw [norm_div]
        have hnum : ‖-dφDeltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ *
            (defPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃ + δφ (w₂ + deltaS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃)) +
          (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃) * defS N hs₀ hR₀ hR₀_le h v₂ w₀ w₁ w₂ w₃‖ ≤
            (1 + 6 * B1) * (M_dPhi + D_δφ + M_dS) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_neg, norm_mul]
          have ha := mul_le_mul (h7.trans (by linarith : 6 * B1 ≤ 1 + 6 * B1)) hdPhi_δ (norm_nonneg _) (by positivity)
          have hb := mul_le_mul h1p4 hdS_bd (norm_nonneg _) (by positivity)
          linarith
        exact div_le_div₀ (by positivity) hnum (half_pos hdet0_pos) hdet_lb
    have hcd_rφ : ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ :=
      holo_polydisc4_real_contDiffAt hr_rem hr_rem hr_rem hr_rem hM_rem_nn
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hrem_holo_comp isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).1)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hrem_bd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).1)
    have hcd_rs : ContDiffAt ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) =>
        (remS N hs₀ hR₀ hR₀_le h v₂ δφ (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)).re) p₀ :=
      holo_polydisc4_real_contDiffAt hr_rem hr_rem hr_rem hr_rem hM_rem_nn
        (fun w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hrem_holo_comp isOpen_ball differentiableOn_id (differentiableOn_const _)
          (differentiableOn_const _) (differentiableOn_const _) (fun _ h => h) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ _ => hw₃)).2)
        (fun w₀ hw₀ w₂ hw₂ w₃ hw₃ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) differentiableOn_id
          (differentiableOn_const _) (differentiableOn_const _) (fun _ _ => hw₀) (fun _ h => h) (fun _ _ => hw₂) (fun _ _ => hw₃)).2)
        (fun w₀ hw₀ w₁ hw₁ w₃ hw₃ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          differentiableOn_id (differentiableOn_const _) (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ h => h) (fun _ _ => hw₃)).2)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ => (hrem_holo_comp isOpen_ball (differentiableOn_const _) (differentiableOn_const _)
          (differentiableOn_const _) differentiableOn_id (fun _ _ => hw₀) (fun _ _ => hw₁) (fun _ _ => hw₂) (fun _ h => h)).2)
        (fun w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃ => (hrem_bd w₀ hw₀ w₁ hw₁ w₂ hw₂ w₃ hw₃).2)
    exact ⟨hcd_Δφ, hcd_Δs, hcd_rφ, hcd_rs⟩
  exact ⟨fun p hp => (hat p hp).1.contDiffWithinAt,
         fun p hp => (hat p hp).2.1.contDiffWithinAt,
         fun p hp => (hat p hp).2.2.1.contDiffWithinAt,
         fun p hp => (hat p hp).2.2.2.contDiffWithinAt⟩

end SmoothAvg

/-! ### Part 4: Exact Collar ODE Pushforwards for System 1 and System 2 -/

/-- Exact pushforward of a System 1 averaged ODE trajectory `(x(θ), s(θ))` to System 1 collar
coordinates `φ(θ) = x(θ) + Δφ₁`, `r(θ) = (2N + s(θ) + Δs₁)⁻¹`, matching
`CollarGeometry.collarDrift1`! -/
theorem sys1_real_collar_ode (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (c : ℝ) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8))
    {x s : ℝ → ℝ} {θ : ℝ}
    (hs : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8))
    (hsΔ : (s θ : ℂ) + deltaS N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
      (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7))
    (hdet : detDW N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
      (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ≠ 0)
    (hx_ode : HasDerivAt x
      (2 * (N : ℝ) + s θ + (Bphi N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
        (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (s θ : ℂ) (c : ℂ)).re +
        (remPhi N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
          (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (fun _ => 0) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ)
    (hs_ode : HasDerivAt s
      ((Bs N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
        (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (s θ : ℂ) (c : ℂ)).re +
        (remS N hs₀ hR₀ hR₀_le (hSys1 N hN hs₀ c₀ hR₀ hR₀_le)
          (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le) (fun _ => 0) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ) :
    let h1 := hSys1 N hN hs₀ c₀ hR₀ hR₀_le
    let v1 := v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le
    let φ_fn : ℝ → ℝ := fun t => x t + (deltaPhi N hs₀ hR₀ hR₀_le h1 v1 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
    let r_fn : ℝ → ℝ := fun t => (2 * (N : ℝ) + s t + (deltaS N hs₀ hR₀ hR₀_le h1 v1 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re)⁻¹
    0 < r_fn θ ∧ r_fn θ < 1 / 4 ∧
    HasDerivAt φ_fn (1 / r_fn θ) θ ∧
    HasDerivAt r_fn (collarDrift1 θ (φ_fn θ) (r_fn θ) c) θ := by
  intro h1 v1 φ_fn r_fn
  let S_fn : ℝ → ℝ := fun t => s t + (deltaS N hs₀ hR₀ hR₀_le h1 v1 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
  have hreal := avg_real_valued N hs₀ hR₀ hR₀_le h1 v1 (fun _ => 0) (fun _ _ => rfl)
    θ (x θ) (s θ) c hs hc hsΔ
  have hS_c : (S_fn θ : ℂ) = (s θ : ℂ) + deltaS N hs₀ hR₀ hR₀_le h1 v1 (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    apply Complex.ext <;> simp [S_fn, hreal.2.1]
  have hS_mem7 : (S_fn θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) := hS_c ▸ hsΔ
  have hS_mem0 : (S_fn θ : ℂ) ∈ ball (s₀ : ℂ) R₀ := ball_subset_ball (radQ_le_R₀ hR₀ 7) hS_mem7
  have hS_pos : 0 < S_fn θ := by
    have h1' : dist (S_fn θ : ℂ) (s₀ : ℂ) < R₀ := mem_ball.mp hS_mem0
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1'
    rcases hs₀ with rfl | rfl <;> linarith
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2NS_gt4 : 4 < 2 * (N : ℝ) + S_fn θ := by linarith
  have h2NS_pos : 0 < 2 * (N : ℝ) + S_fn θ := by linarith
  have hr_eq : ∀ t, r_fn t = (2 * (N : ℝ) + S_fn t)⁻¹ := fun t => by dsimp only [r_fn, S_fn]; ring_nf
  have hr_pos : 0 < r_fn θ := by rw [hr_eq]; positivity
  have hr_lt : r_fn θ < 1 / 4 := by
    rw [hr_eq, inv_eq_one_div]
    exact div_lt_div_of_pos_left one_pos (by norm_num) h2NS_gt4
  obtain ⟨hd_φ, hd_S⟩ := real_pullback_ode N hs₀ hR₀ hR₀_le h1 v1 (fun _ => 0) (fun _ _ => rfl)
    c hc hs hsΔ hdet hx_ode hs_ode
  refine ⟨hr_pos, hr_lt, ?_, ?_⟩
  · refine hd_φ.congr_deriv ?_
    rw [hr_eq, one_div, inv_inv]
    simp [S_fn]
  · have h2NS_d : HasDerivAt (fun t => 2 * (N : ℝ) + S_fn t)
        ((h1.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re +
         (v1.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re) θ :=
      hd_S.const_add (2 * (N : ℝ))
    have hr_d : HasDerivAt r_fn
        (-((h1.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re +
           (v1.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re) / (2 * (N : ℝ) + S_fn θ) ^ 2) θ := by
      have heq : r_fn = fun t => (2 * (N : ℝ) + S_fn t)⁻¹ := funext hr_eq
      rw [heq]
      exact h2NS_d.inv (ne_of_gt h2NS_pos)
    refine hr_d.congr_deriv ?_
    have hh_ev := hSys1_eval_real N hN hs₀ c₀ hR₀ hR₀_le θ (φ_fn θ) (S_fn θ) c hS_mem0
    have hv_ev := v2Sys1_eval_real N hN hs₀ c₀ hR₀ hR₀_le θ (φ_fn θ) (S_fn θ) c
    dsimp only [h1, v1] at hh_ev hv_ev ⊢
    rw [hh_ev, hv_ev, hr_eq]
    unfold collarDrift1
    set r0 : ℝ := (2 * (N : ℝ) + S_fn θ)⁻¹
    have hdiv_sq : ∀ x : ℝ, -x / (2 * (N : ℝ) + S_fn θ) ^ 2 = -r0 ^ 2 * x := fun x => by
      dsimp only [r0]; rw [div_eq_mul_inv, inv_pow]; ring
    rw [hdiv_sq]
    ring

/-- Exact pushforward of a System 2 averaged ODE trajectory `(x(θ), s(θ))` to System 2 collar
coordinates `φ(θ) = x(θ) + Δφ₂`, `r(θ) = (2N + s(θ) + Δs₂)⁻¹`, matching
`CollarGeometry.collarDrift2` and `HopfPoly.hbVal`! -/
theorem sys2_real_collar_ode (N : ℕ) (hN : 40 ≤ N)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (c : ℝ) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8))
    {x s : ℝ → ℝ} {θ : ℝ}
    (hs : (s θ : ℂ) ∈ ball ((13 / 14 : ℝ) : ℂ) (radQ R₀ 8))
    (hsΔ : (s θ : ℂ) + deltaS N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
      (v2Sys2 N hN c₀ hR₀ hR₀_le) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ∈ ball ((13 / 14 : ℝ) : ℂ) (radQ R₀ 7))
    (hdet : detDW N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
      (v2Sys2 N hN c₀ hR₀ hR₀_le) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ≠ 0)
    (hx_ode : HasDerivAt x
      (2 * (N : ℝ) + s θ + (Bphi N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
        (v2Sys2 N hN c₀ hR₀ hR₀_le) (s θ : ℂ) (c : ℂ)).re +
        (remPhi N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
          (v2Sys2 N hN c₀ hR₀ hR₀_le) (deltaPhiSys2 N) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ)
    (hs_ode : HasDerivAt s
      ((Bs N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
        (v2Sys2 N hN c₀ hR₀ hR₀_le) (s θ : ℂ) (c : ℂ)).re +
        (remS N (Or.inl rfl) hR₀ hR₀_le (hSys2 N hN c₀ hR₀ hR₀_le)
          (v2Sys2 N hN c₀ hR₀ hR₀_le) (deltaPhiSys2 N) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ) :
    let h2 := hSys2 N hN c₀ hR₀ hR₀_le
    let v2 := v2Sys2 N hN c₀ hR₀ hR₀_le
    let φ_fn : ℝ → ℝ := fun t => x t + (deltaPhi N (Or.inl rfl) hR₀ hR₀_le h2 v2 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
    let r_fn : ℝ → ℝ := fun t => (2 * (N : ℝ) + s t + (deltaS N (Or.inl rfl) hR₀ hR₀_le h2 v2 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re)⁻¹
    0 < r_fn θ ∧ r_fn θ < 1 / 4 ∧
    HasDerivAt φ_fn (1 / r_fn θ + (r_fn θ) ^ 119 / (HopfPoly.hbVal (r_fn θ)) ^ 2) θ ∧
    HasDerivAt r_fn (collarDrift2 θ (φ_fn θ) (r_fn θ) c) θ := by
  intro h2 v2 φ_fn r_fn
  let S_fn : ℝ → ℝ := fun t => s t + (deltaS N (Or.inl rfl) hR₀ hR₀_le h2 v2 (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
  have hreal := avg_real_valued N (Or.inl rfl) hR₀ hR₀_le h2 v2 (deltaPhiSys2 N)
    (fun r _ => deltaPhiSys2_im_ofReal N r) θ (x θ) (s θ) c hs hc hsΔ
  have hS_c : (S_fn θ : ℂ) = (s θ : ℂ) + deltaS N (Or.inl rfl) hR₀ hR₀_le h2 v2 (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    apply Complex.ext <;> simp [S_fn, hreal.2.1]
  have hS_mem7 : (S_fn θ : ℂ) ∈ ball ((13 / 14 : ℝ) : ℂ) (radQ R₀ 7) := hS_c ▸ hsΔ
  have hS_mem0 : (S_fn θ : ℂ) ∈ ball ((13 / 14 : ℝ) : ℂ) R₀ := ball_subset_ball (radQ_le_R₀ hR₀ 7) hS_mem7
  have hS_pos : 0 < S_fn θ := by
    have h1' : dist (S_fn θ : ℂ) ((13 / 14 : ℝ) : ℂ) < R₀ := mem_ball.mp hS_mem0
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1'
    linarith
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2NS_gt4 : 4 < 2 * (N : ℝ) + S_fn θ := by linarith
  have h2NS_pos : 0 < 2 * (N : ℝ) + S_fn θ := by linarith
  have hr_eq : ∀ t, r_fn t = (2 * (N : ℝ) + S_fn t)⁻¹ := fun t => by dsimp only [r_fn, S_fn]; ring_nf
  have hr_pos : 0 < r_fn θ := by rw [hr_eq]; positivity
  have hr_lt : r_fn θ < 1 / 4 := by
    rw [hr_eq, inv_eq_one_div]
    exact div_lt_div_of_pos_left one_pos (by norm_num) h2NS_gt4
  obtain ⟨hd_φ, hd_S⟩ := real_pullback_ode N (Or.inl rfl) hR₀ hR₀_le h2 v2 (deltaPhiSys2 N)
    (fun r _ => deltaPhiSys2_im_ofReal N r) c hc hs hsΔ hdet hx_ode hs_ode
  refine ⟨hr_pos, hr_lt, ?_, ?_⟩
  · refine hd_φ.congr_deriv ?_
    have hinv : 1 / r_fn θ = 2 * (N : ℝ) + S_fn θ := by rw [hr_eq, one_div, inv_inv]
    have hδ_re : (deltaPhiSys2 N (S_fn θ : ℂ)).re =
        ((2 * (N : ℝ) + S_fn θ)⁻¹) ^ 119 / (HopfPoly.hbVal ((2 * (N : ℝ) + S_fn θ)⁻¹)) ^ 2 := by
      unfold deltaPhiSys2 HopfPoly.hbVal
      rw [rC_ofReal, b2C_ofReal]
      set r0 : ℝ := (2 * (N : ℝ) + S_fn θ)⁻¹
      set b0 : ℝ := (1 + r0 - r0 ^ 2) * (2 - r0 - r0 ^ 2 + r0 ^ 3)
      have heq : ((r0 : ℂ) ^ 119) / ((b0 : ℂ) ^ 2) = (((r0 ^ 119 / b0 ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
      rw [heq, Complex.ofReal_re]
    rw [hinv, hr_eq, ← hδ_re]
  · have h2NS_d : HasDerivAt (fun t => 2 * (N : ℝ) + S_fn t)
        ((h2.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re +
         (v2.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re) θ :=
      hd_S.const_add (2 * (N : ℝ))
    have hr_d : HasDerivAt r_fn
        (-((h2.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re +
           (v2.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re) / (2 * (N : ℝ) + S_fn θ) ^ 2) θ := by
      have heq : r_fn = fun t => (2 * (N : ℝ) + S_fn t)⁻¹ := funext hr_eq
      rw [heq]
      exact h2NS_d.inv (ne_of_gt h2NS_pos)
    refine hr_d.congr_deriv ?_
    have hh_ev := hSys2_eval_real N hN c₀ hR₀ hR₀_le θ (φ_fn θ) (S_fn θ) c hS_mem0
    have hv_ev := v2Sys2_eval_real N hN c₀ hR₀ hR₀_le θ (φ_fn θ) (S_fn θ) c
    dsimp only [h2, v2] at hh_ev hv_ev ⊢
    rw [hh_ev, hv_ev, hr_eq]
    unfold collarDrift2 HopfPoly.haVal
    set r0 : ℝ := (2 * (N : ℝ) + S_fn θ)⁻¹
    have hdiv_sq : ∀ x : ℝ, -x / (2 * (N : ℝ) + S_fn θ) ^ 2 = -r0 ^ 2 * x := fun x => by
      dsimp only [r0]; rw [div_eq_mul_inv, inv_pow]; ring
    rw [hdiv_sq]
    ring

/-! ### Part 5: Uniform-in-`(N, θ, x)` `C^K` Cauchy Bounds & Packaged Averaging Theorems -/

/-- Helper: real mixed partial derivative of `(g s c).re` equals the real part of the complex
mixed partial derivative of `g` when `g` is separately holomorphic and real on reals! -/
private lemma real_mixed_iteratedDeriv_eq_re {g : ℂ → ℂ → ℂ} {s₀ c₀ r₁ r₂ M : ℝ}
    (hM : 0 ≤ M)
    (hg₁ : ∀ c ∈ ball (c₀ : ℂ) r₂, DifferentiableOn ℂ (fun s => g s c) (ball (s₀ : ℂ) r₁))
    (hg₂ : ∀ s ∈ ball (s₀ : ℂ) r₁, DifferentiableOn ℂ (fun c => g s c) (ball (c₀ : ℂ) r₂))
    (hbd : ∀ s ∈ ball (s₀ : ℂ) r₁, ∀ c ∈ ball (c₀ : ℂ) r₂, ‖g s c‖ ≤ M)
    (hreal : ∀ s c : ℝ, (s : ℂ) ∈ ball (s₀ : ℂ) r₁ → (c : ℂ) ∈ ball (c₀ : ℂ) r₂ → (g s c).im = 0)
    (k l : ℕ) {s c : ℝ} (hs : (s : ℂ) ∈ ball (s₀ : ℂ) r₁) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) r₂) :
    iteratedDeriv l (fun c' : ℝ => iteratedDeriv k (fun s' : ℝ => (g (s' : ℂ) (c' : ℂ)).re) s) c =
      (iteratedDeriv l (fun c' : ℂ => iteratedDeriv k (fun s' : ℂ => g s' c') (s : ℂ)) (c : ℂ)).re := by
  have hre_of_im0 : ∀ (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) (m : ℕ),
      DifferentiableOn ℂ f (ball z₀ r) →
      (∀ x : ℝ, (x : ℂ) ∈ ball z₀ r → (f (x : ℂ)).im = 0) →
      ∀ x : ℝ, (x : ℂ) ∈ ball z₀ r →
        ((iteratedDeriv m (fun t : ℝ => (f (t : ℂ)).re) x : ℝ) : ℂ) = iteratedDeriv m f (x : ℂ) := by
    intro f z₀ r m hf hf_im x hx
    have hcomp := SeriesLimits.iteratedDeriv_comp_ofReal isOpen_ball hf m x hx
    have hopen : IsOpen {t : ℝ | (t : ℂ) ∈ ball z₀ r} := isOpen_ball.preimage Complex.continuous_ofReal
    have hev : (fun t : ℝ => ((f (t : ℂ)).re : ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => f (t : ℂ)) := by
      filter_upwards [hopen.mem_nhds hx] with t ht
      apply Complex.ext <;> simp [hf_im t ht]
    have hiter_eq := hev.iteratedDeriv_eq m
    have hiter_re : iteratedDeriv m (fun t : ℝ => ((f (t : ℂ)).re : ℂ)) x =
        ((iteratedDeriv m (fun t : ℝ => (f (t : ℂ)).re) x : ℝ) : ℂ) := by
      have hcomm : ∀ (n : ℕ) (φ : ℝ → ℝ) (y : ℝ),
          iteratedDeriv n (fun t : ℝ => (φ t : ℂ)) y = ((iteratedDeriv n φ y : ℝ) : ℂ) := by
        intro n
        induction n with
        | zero => intro φ y; simp
        | succ n ih =>
          intro φ y
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfn : iteratedDeriv n (fun t : ℝ => (φ t : ℂ)) = fun t => ((iteratedDeriv n φ t : ℝ) : ℂ) :=
            funext fun t => ih φ t
          rw [hfn]
          by_cases hd : DifferentiableAt ℝ (iteratedDeriv n φ) y
          · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd.hasDerivAt).deriv
          · have hnd : ¬DifferentiableAt ℝ (fun t : ℝ => ((iteratedDeriv n φ t : ℝ) : ℂ)) y := by
              intro h
              exact hd (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y h.hasDerivAt).differentiableAt
            rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, Complex.ofReal_zero]
      exact hcomm m (fun t => (f (t : ℂ)).re) x
    rw [← hiter_re, hiter_eq, hcomp]
  have hinner_holo : DifferentiableOn ℂ (fun c' : ℂ => iteratedDeriv k (fun s' : ℂ => g s' c') (s : ℂ)) (ball (c₀ : ℂ) r₂) :=
    holo_iteratedDeriv_param_of_separately_holo k hM hg₂ hg₁ (fun c' hc' s' hs' => hbd s' hs' c' hc') (s : ℂ) hs
  have hinner_eq : ∀ c' : ℝ, (c' : ℂ) ∈ ball (c₀ : ℂ) r₂ →
      ((iteratedDeriv k (fun s' : ℝ => (g (s' : ℂ) (c' : ℂ)).re) s : ℝ) : ℂ) =
        iteratedDeriv k (fun s' : ℂ => g s' (c' : ℂ)) (s : ℂ) :=
    fun c' hc' => hre_of_im0 (fun s' => g s' (c' : ℂ)) (s₀ : ℂ) r₁ k (hg₁ (c' : ℂ) hc')
      (fun s' hs' => hreal s' c' hs' hc') s hs
  have hinner_im : ∀ c' : ℝ, (c' : ℂ) ∈ ball (c₀ : ℂ) r₂ →
      (iteratedDeriv k (fun s' : ℂ => g s' (c' : ℂ)) (s : ℂ)).im = 0 := fun c' hc' => by
    rw [← hinner_eq c' hc', Complex.ofReal_im]
  have hopen_c : IsOpen {c' : ℝ | (c' : ℂ) ∈ ball (c₀ : ℂ) r₂} := isOpen_ball.preimage Complex.continuous_ofReal
  have hev_c : (fun c' : ℝ => iteratedDeriv k (fun s' : ℝ => (g (s' : ℂ) (c' : ℂ)).re) s) =ᶠ[𝓝 c]
      (fun c' : ℝ => (iteratedDeriv k (fun s' : ℂ => g s' (c' : ℂ)) (s : ℂ)).re) := by
    filter_upwards [hopen_c.mem_nhds hc] with c' hc'
    have := congrArg Complex.re (hinner_eq c' hc')
    simpa using this
  rw [hev_c.iteratedDeriv_eq l]
  have houter := hre_of_im0 (fun c' : ℂ => iteratedDeriv k (fun s' : ℂ => g s' c') (s : ℂ))
    (c₀ : ℂ) r₂ l hinner_holo hinner_im c hc
  have := congrArg Complex.re houter
  simpa using this

/-- **Uniform-in-`N` Generic Averaging `C^K` Bounds**:
For any uniform family `(h_N, v2_N, η_N, δφ_N)` with `h_N.wnorm ≤ C_h * η_N`,
`v2_N.wnorm ≤ C_v * η_N^2`, `h_N.coeff 0 0 = 0`, and `‖δφ_N‖ ≤ C_δ * η_N^7` on `ball s₀ (radQ R₀ 7)`,
there exist `η₀ > 0` and for every `k : ℕ` constants `C_B, C_Bs3, C_Δk, C_Rk ≥ 0` (independent of
`N`, `θ`, `x`, `s`, `c`) bounding `iteratedFDeriv ℝ k` of `Bphi`, `Bs - As_2`, `deltaPhi`,
`deltaS`, `remPhi`, `remS` on `ℝ × Ioo (s₀ - radQ R₀ 8 / 2) (s₀ + radQ R₀ 8 / 2) × Ioo (c₀ - radQ R₀ 8 / 2) (c₀ + radQ R₀ 8 / 2)`! -/
theorem avg_uniform_CK_bounds {s₀ c₀ R₀ C_h C_v C_δ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (hCh : 0 ≤ C_h) (hCv : 0 ≤ C_v) (hCδ : 0 ≤ C_δ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ k : ℕ, ∃ (C_B C_Bs3 C_Δk C_Rk : ℝ), 0 ≤ C_B ∧ 0 ≤ C_Bs3 ∧ 0 ≤ C_Δk ∧ 0 ≤ C_Rk ∧
        ∀ (N : ℕ) (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) {η : ℝ} (δφ : ℂ → ℂ),
          0 < η → η ≤ η₀ → η ≤ 1 →
          (∀ s c, h.coeff 0 0 s c = 0) →
          h.wnorm ≤ C_h * η → v₂.wnorm ≤ C_v * η ^ 2 →
          DifferentiableOn ℂ δφ (ball (s₀ : ℂ) (radQ R₀ 7)) →
          (∀ z ∈ ball (s₀ : ℂ) (radQ R₀ 7), ‖δφ z‖ ≤ C_δ * η ^ 7) →
          let Us := Ioo (s₀ - radQ R₀ 8 / 2) (s₀ + radQ R₀ 8 / 2)
          let Uc := Ioo (c₀ - radQ R₀ 8 / 2) (c₀ + radQ R₀ 8 / 2)
          (∀ (p : EuclideanSpace ℝ (Fin 2)), p.ofLp 0 ∈ Us → p.ofLp 1 ∈ Uc →
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) =>
              (Bphi N hs₀ hR₀ hR₀_le h v₂ (q.ofLp 0) (q.ofLp 1)).re) p‖ ≤ C_B * η ^ 2 ∧
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) =>
              (Bs N hs₀ hR₀ hR₀_le h v₂ (q.ofLp 0) (q.ofLp 1) -
                ((D6 N hs₀ hR₀ hR₀_le h v₂).As 2).coeff 0 0 (q.ofLp 0) (q.ofLp 1)).re) p‖ ≤ C_Bs3 * η ^ 3) ∧
          (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ Us → p.ofLp 2 ∈ Uc →
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) =>
              (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) p‖ ≤ C_Δk * η ∧
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) =>
              (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) p‖ ≤ C_Δk * η ∧
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) =>
              (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) p‖ ≤ C_Rk * η ^ 7 ∧
            ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) =>
              (remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)).re) p‖ ≤ C_Rk * η ^ 7) := by
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hCh hCv 6 (by omega)
  obtain ⟨C_R, C_Δ, η₀, hCR_nn, hCΔ_pos, hη₀_pos, hrem_all⟩ :=
    norm_remPhi_remS_le (s₀ := s₀) (c₀ := c₀) (R₀ := R₀) hs₀ hR₀ hR₀_le hCh hCv hCδ (zero_le_one : (0 : ℝ) ≤ 1)
  have hr8_pos : 0 < radQ R₀ 8 := radQ_pos hR₀ (by omega)
  have hr6_pos : 0 < radQ R₀ 6 := radQ_pos hR₀ (by omega)
  set δ₂ : ℝ := radQ R₀ 6 / 2
  set δ₃ : ℝ := min (1 / 2 : ℝ) (radQ R₀ 8 / 2)
  have hδ₂_pos : 0 < δ₂ := half_pos hr6_pos
  have hδ₃_pos : 0 < δ₃ := lt_min (by norm_num) (half_pos hr8_pos)
  refine ⟨η₀, hη₀_pos, fun k => ?_⟩
  let fac2 : ℝ := (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 / δ₂ ^ k
  let fac3 : ℝ := (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 / δ₃ ^ k
  refine ⟨fac2 * (5 * C6), fac2 * (4 * C6), fac3 * C_Δ, fac3 * C_R,
    by positivity, by positivity, by positivity, by positivity,
    fun N h v₂ η δφ hη0 hη_le hη1 hh0 hh_bd hv_bd hδφ_holo hδφ_bd => ?_⟩
  have hC6 := hC6_all N h v₂ hη0.le hh_bd hv_bd
  have hrem := hrem_all N h v₂ δφ hη0 hη_le hh_bd hv_bd hδφ_bd
  have h1_exact := avgStage_one_exact N hs₀ hR₀ hR₀_le h v₂ hh0
  have hmono1 := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show 1 ≤ 6 by omega) (by omega) 1 le_rfl
  have hA1φ_0 : ∀ s c, ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ 1).coeff 0 0 s c = 0 := fun s c => by
    rw [congrFun (congrFun (congrFun (congrFun hmono1.2.2.1 0) 0) s) c]
    exact h1_exact.2.1 0 0 s c
  have hA1s_0 : ∀ s c, ((D6 N hs₀ hR₀ hR₀_le h v₂).As 1).coeff 0 0 s c = 0 := fun s c => by
    rw [congrFun (congrFun (congrFun (congrFun hmono1.2.2.2 0) 0) s) c]
    exact h1_exact.1 0 0 s c
  have hsub86 : radQ R₀ 8 / 2 ≤ radQ R₀ 6 / 2 :=
    div_le_div_of_nonneg_right (radQ_anti hR₀ (by omega)) zero_le_two
  constructor
  · -- 2-variable bounds for Bphi and Bs - As_2
    have hBφ_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bphi N hs₀ hR₀ hR₀_le h v₂ s c‖ ≤ 5 * C6 * η ^ 2 := fun s hs c hc => by
      unfold Bphi
      have hIcc : Finset.Icc 1 6 = insert 1 (Finset.Icc 2 6) := by decide
      rw [hIcc, Finset.sum_insert (by decide), hA1φ_0 s c, zero_add]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 2 6, ‖((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q).coeff 0 0 s c‖
          ≤ ∑ _q ∈ Finset.Icc 2 6, (C6 * η ^ 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq2 : 2 ≤ q := (Finset.mem_Icc.mp hq).1
            have hev := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q) le_rfl 0 (φ := 0) (by simp) hs hc
            rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).1] at hev
            simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
            exact hev.trans ((hC6 q).2.2.1.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hη0.le hη1 hq2) (by linarith)))
        _ = 5 * C6 * η ^ 2 := by rw [Finset.sum_const, show (Finset.Icc 2 6).card = 5 by decide, nsmul_eq_mul]; ring
    have hBs3_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bs N hs₀ hR₀ hR₀_le h v₂ s c - ((D6 N hs₀ hR₀ hR₀_le h v₂).As 2).coeff 0 0 s c‖ ≤ 4 * C6 * η ^ 3 :=
      fun s hs c hc => by
      unfold Bs
      have hIcc : Finset.Icc 1 6 = insert 1 (insert 2 (Finset.Icc 3 6)) := by decide
      rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), hA1s_0 s c, zero_add, add_sub_cancel_left]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 3 6, ‖((D6 N hs₀ hR₀ hR₀_le h v₂).As q).coeff 0 0 s c‖
          ≤ ∑ _q ∈ Finset.Icc 3 6, (C6 * η ^ 3) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
            have hev := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).As q) le_rfl 0 (φ := 0) (by simp) hs hc
            rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q _ _ _ _).2] at hev
            simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
            exact hev.trans ((hC6 q).2.2.2.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hη0.le hη1 hq3) (by linarith)))
        _ = 4 * C6 * η ^ 3 := by rw [Finset.sum_const, show (Finset.Icc 3 6).card = 4 by decide, nsmul_eq_mul]; ring
    have hdiff2 := differentiableOn_Bphi_Bs N hs₀ hR₀ hR₀_le h v₂
    have h2_Bφ := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).1) (fun s hs => (hdiff2.2 s hs).1) hBφ_bd).2 k
    have h2_Bs3 := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).2.sub (((D6 N hs₀ hR₀ hR₀_le h v₂).As 2).holo_s 0 0 c hc))
      (fun s hs => (hdiff2.2 s hs).2.sub (((D6 N hs₀ hR₀ hR₀_le h v₂).As 2).holo_c 0 0 s hs)) hBs3_bd).2 k
    intro p hp0 hp1
    have hp_in6 : p.ofLp 0 ∈ Ioo (s₀ - radQ R₀ 6 / 2) (s₀ + radQ R₀ 6 / 2) ∧
        p.ofLp 1 ∈ Ioo (c₀ - radQ R₀ 6 / 2) (c₀ + radQ R₀ 6 / 2) :=
      ⟨⟨by linarith [hp0.1], by linarith [hp0.2]⟩, ⟨by linarith [hp1.1], by linarith [hp1.2]⟩⟩
    refine ⟨(h2_Bφ p hp_in6).trans_eq (by dsimp only [fac2, δ₂]; rw [min_self]; ring),
            (h2_Bs3 p hp_in6).trans_eq (by dsimp only [fac2, δ₂]; rw [min_self]; ring)⟩
  · -- 3-variable bounds for deltaPhi, deltaS, remPhi, remS (centered at x₀ = p.ofLp 0!)
    intro θ p hp1 hp2
    set x₀ : ℝ := p.ofLp 0
    have hball_im : ∀ φ ∈ ball (x₀ : ℂ) 1, |φ.im| < 1 := fun φ hφ => by
      have h1 : ‖φ - (x₀ : ℂ)‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hφ
      have h2 : |φ.im| ≤ ‖φ - (x₀ : ℂ)‖ := by simpa [Complex.sub_im] using Complex.abs_im_le_norm (φ - (x₀ : ℂ))
      exact lt_of_le_of_lt h2 h1
    have hp_mem : p.ofLp 0 ∈ Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) ∧
        p.ofLp 1 ∈ Ioo (s₀ - radQ R₀ 8 / 2) (s₀ + radQ R₀ 8 / 2) ∧
        p.ofLp 2 ∈ Ioo (c₀ - radQ R₀ 8 / 2) (c₀ + radQ R₀ 8 / 2) :=
      ⟨⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩, hp1, hp2⟩
    have hmin3 : min (1 / 2 : ℝ) (min (radQ R₀ 8 / 2) (radQ R₀ 8 / 2)) = δ₃ := by
      rw [min_self]
    have hΔ_diff := differentiableOn_deltaPhi_deltaS N hs₀ hR₀ hR₀_le h v₂ θ
    have hrem_diff := differentiableOn_remPhi_remS_3D N hs₀ hR₀ hR₀_le h v₂ δφ hδφ_holo one_pos θ
      (by positivity : 0 ≤ 1 + C_Δ * η)
      (fun hφ hs hc => by
        rw [Complex.add_im]
        have h1 := (Complex.abs_im_le_norm _).trans (hrem θ hφ.le hs hc).1
        exact (abs_add_le _ _).trans (by linarith))
      (fun hφ hs hc => (hrem θ hφ.le hs hc).2.2.1)
      (fun hφ hs hc => by
        have hlb := (hrem θ hφ.le hs hc).2.2.2.1
        intro h0; rw [h0, norm_zero] at hlb; linarith)
    have hsub87 : radQ R₀ 8 ≤ radQ R₀ 7 := radQ_anti hR₀ (by omega)
    have hsub86 : radQ R₀ 8 ≤ radQ R₀ 6 := radQ_anti hR₀ (by omega)
    have h3_Δφ := (holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le (x₀ := x₀) one_pos hr8_pos hr8_pos (by positivity)
      (fun s hs c hc => (hΔ_diff.1 s (ball_subset_ball hsub86 hs) c (ball_subset_ball hsub86 hc)).1.differentiableOn)
      (fun φ _ c hc => ((hΔ_diff.2.1 φ c (ball_subset_ball hsub87 hc)).1).mono (ball_subset_ball hsub87))
      (fun φ _ s hs => ((hΔ_diff.2.2 φ s (ball_subset_ball hsub86 hs)).1).mono (ball_subset_ball hsub86))
      (fun φ hφ s hs c hc => (hrem θ (hball_im φ hφ).le hs hc).1)).2 k p hp_mem
    have h3_Δs := (holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le (x₀ := x₀) one_pos hr8_pos hr8_pos (by positivity)
      (fun s hs c hc => (hΔ_diff.1 s (ball_subset_ball hsub86 hs) c (ball_subset_ball hsub86 hc)).2.differentiableOn)
      (fun φ _ c hc => ((hΔ_diff.2.1 φ c (ball_subset_ball hsub87 hc)).2).mono (ball_subset_ball hsub87))
      (fun φ _ s hs => ((hΔ_diff.2.2 φ s (ball_subset_ball hsub86 hs)).2).mono (ball_subset_ball hsub86))
      (fun φ hφ s hs c hc => (hrem θ (hball_im φ hφ).le hs hc).2.1)).2 k p hp_mem
    have h3_rφ := (holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le (x₀ := x₀) one_pos hr8_pos hr8_pos (by positivity)
      (fun s hs c hc => ((hrem_diff.1 s hs c hc).1).mono fun φ hφ => hball_im φ hφ)
      (fun φ hφ c hc => (hrem_diff.2.1 φ (hball_im φ hφ) c hc).1)
      (fun φ hφ s hs => (hrem_diff.2.2 φ (hball_im φ hφ) s hs).1)
      (fun φ hφ s hs c hc => (hrem θ (hball_im φ hφ).le hs hc).2.2.2.2.1)).2 k p hp_mem
    have h3_rs := (holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le (x₀ := x₀) one_pos hr8_pos hr8_pos (by positivity)
      (fun s hs c hc => ((hrem_diff.1 s hs c hc).2).mono fun φ hφ => hball_im φ hφ)
      (fun φ hφ c hc => (hrem_diff.2.1 φ (hball_im φ hφ) c hc).2)
      (fun φ hφ s hs => (hrem_diff.2.2 φ (hball_im φ hφ) s hs).2)
      (fun φ hφ s hs c hc => (hrem θ (hball_im φ hφ).le hs hc).2.2.2.2.2)).2 k p hp_mem
    rw [hmin3] at h3_Δφ h3_Δs h3_rφ h3_rs
    exact ⟨h3_Δφ.trans_eq (by dsimp only [fac3]; ring),
           h3_Δs.trans_eq (by dsimp only [fac3]; ring),
           h3_rφ.trans_eq (by dsimp only [fac3]; ring),
           h3_rs.trans_eq (by dsimp only [fac3]; ring)⟩

/-- Helper: mixed partial derivative Cauchy bound for the difference of two separately holomorphic
functions `F, G : ℂ → ℂ → ℂ` on `ball s₀ r ×ˢ ball c₀ r`. -/
private lemma norm_mixed_iteratedDeriv_sub_le {F G : ℂ → ℂ → ℂ} {s₀ c₀ : ℂ} {r M_diff : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M_diff)
    (hF₁ : ∀ c ∈ ball c₀ r, DifferentiableOn ℂ (fun s => F s c) (ball s₀ r))
    (hF₂ : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun c => F s c) (ball c₀ r))
    (hG₁ : ∀ c ∈ ball c₀ r, DifferentiableOn ℂ (fun s => G s c) (ball s₀ r))
    (hG₂ : ∀ s ∈ ball s₀ r, DifferentiableOn ℂ (fun c => G s c) (ball c₀ r))
    (hF_bd : ∃ MF ≥ 0, ∀ s ∈ ball s₀ r, ∀ c ∈ ball c₀ r, ‖F s c‖ ≤ MF)
    (hG_bd : ∃ MG ≥ 0, ∀ s ∈ ball s₀ r, ∀ c ∈ ball c₀ r, ‖G s c‖ ≤ MG)
    (hdiff_bd : ∀ s ∈ ball s₀ r, ∀ c ∈ ball c₀ r, ‖F s c - G s c‖ ≤ M_diff)
    (k l : ℕ) {s c : ℂ} (hs : s ∈ ball s₀ (r / 2)) (hc : c ∈ ball c₀ (r / 2)) :
    ‖iteratedDeriv l (fun c' => iteratedDeriv k (fun s' => F s' c') s) c -
      iteratedDeriv l (fun c' => iteratedDeriv k (fun s' => G s' c') s) c‖ ≤
      (l.factorial : ℝ) * (k.factorial : ℝ) * M_diff / ((r / 2) ^ l * (r / 2) ^ k) := by
  obtain ⟨MF, hMF_nn, hMF⟩ := hF_bd
  obtain ⟨MG, hMG_nn, hMG⟩ := hG_bd
  have hs_in : s ∈ ball s₀ r := ball_subset_ball (half_lt_self hr).le hs
  have hc_in : c ∈ ball c₀ r := ball_subset_ball (half_lt_self hr).le hc
  -- First show iteratedDeriv k (F · c' - G · c') s = iteratedDeriv k (F · c') s - iteratedDeriv k (G · c') s
  have hsub_s : ∀ c' ∈ ball c₀ r,
      iteratedDeriv k (fun s' => F s' c' - G s' c') s =
      iteratedDeriv k (fun s' => F s' c') s - iteratedDeriv k (fun s' => G s' c') s := fun c' hc' => by
    have hFc : ContDiffAt ℂ k (fun s' => F s' c') s :=
      ((hF₁ c' hc').contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    have hGc : ContDiffAt ℂ k (fun s' => G s' c') s :=
      ((hG₁ c' hc').contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    exact iteratedDeriv_fun_sub hFc hGc
  have hFc_holo : DifferentiableOn ℂ (fun c' => iteratedDeriv k (fun s' => F s' c') s) (ball c₀ r) :=
    holo_iteratedDeriv_param_of_separately_holo k hMF_nn hF₂ hF₁ (fun c' hc' s' hs' => hMF s' hs' c' hc') s hs_in
  have hGc_holo : DifferentiableOn ℂ (fun c' => iteratedDeriv k (fun s' => G s' c') s) (ball c₀ r) :=
    holo_iteratedDeriv_param_of_separately_holo k hMG_nn hG₂ hG₁ (fun c' hc' s' hs' => hMG s' hs' c' hc') s hs_in
  have hev_c : (fun c' => iteratedDeriv k (fun s' => F s' c' - G s' c') s) =ᶠ[𝓝 c]
      (fun c' => iteratedDeriv k (fun s' => F s' c') s - iteratedDeriv k (fun s' => G s' c') s) := by
    filter_upwards [isOpen_ball.mem_nhds hc_in] with c' hc'
    exact hsub_s c' hc'
  have hiter_sub : iteratedDeriv l (fun c' => iteratedDeriv k (fun s' => F s' c') s) c -
      iteratedDeriv l (fun c' => iteratedDeriv k (fun s' => G s' c') s) c =
      iteratedDeriv l (fun c' => iteratedDeriv k (fun s' => F s' c' - G s' c') s) c := by
    rw [hev_c.iteratedDeriv_eq l]
    have h1 : ContDiffAt ℂ l (fun c' => iteratedDeriv k (fun s' => F s' c') s) c :=
      (hFc_holo.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hc_in) |>.of_le le_top
    have h2 : ContDiffAt ℂ l (fun c' => iteratedDeriv k (fun s' => G s' c') s) c :=
      (hGc_holo.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hc_in) |>.of_le le_top
    exact (iteratedDeriv_fun_sub h1 h2).symm
  rw [hiter_sub]
  have hpd := norm_holo_polydisc_pderiv_le (f := fun c' s' (_ : ℂ) => F s' c' - G s' c')
    (x₀ := c₀) (s₀ := s₀) (c₀ := (0 : ℂ)) hr hr one_pos hM
    (fun s' hs' _ _ => (hF₂ s' hs').sub (hG₂ s' hs'))
    (fun c' hc' _ _ => (hF₁ c' hc').sub (hG₁ c' hc'))
    (fun _ _ _ _ => differentiableOn_const _)
    (fun c' hc' s' hs' _ _ => hdiff_bd s' hs' c' hc')
    l k 0 hc hs (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  simpa only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one] using hpd

/-- Helper: `sin(π z) ≠ 0` on `closedBall (s₀ : ℂ) r` whenever `s₀ ∈ {13/14, 1/14}` and `r ≤ 1 / 200`. -/
private lemma sin_pi_mul_ne_zero_closedBall {s₀ r : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (hr : r ≤ 1 / 200) {z : ℂ} (hz : z ∈ closedBall (s₀ : ℂ) r) :
    Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
  have hdist : ‖z - (s₀ : ℂ)‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  have hre_abs : |z.re - s₀| ≤ r := by
    have h1 := Complex.abs_re_le_norm (z - (s₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    exact h1.trans hdist
  have hre0 : 0 < z.re := by rcases hs₀ with rfl | rfl <;> linarith [(abs_le.mp hre_abs).1]
  have hre1 : z.re < 1 := by rcases hs₀ with rfl | rfl <;> linarith [(abs_le.mp hre_abs).2]
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨m, hm⟩ := hsin
  have hre := congrArg Complex.re hm
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.intCast_re, Complex.intCast_im] at hre
  have hmz : z.re = (m : ℝ) := mul_left_cancel₀ (ne_of_gt Real.pi_pos) (by linarith)
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : (m : ℝ) < 1 := by linarith
  have : (0 : ℤ) < m := by exact_mod_cast hm0
  have : m < (1 : ℤ) := by exact_mod_cast hm1
  omega

/-- **Packaged System 1 Order-6 Averaged Real ODE System**:
For `s₀ ∈ {13/14, 1/14}`, `c₀ = c_star_alt`, `R₀ = 1 / 168`, `δ_s = δ_c = radQ R₀ 8 / 4`,
produces `N₀ ≥ 20` and for every `N ≥ N₀` the real functions `Δφ₁, Δs₁, Bφ₁, Bs₁, Rφ₁, Rs₁`
satisfying:
1. Joint `ContDiffOn ℝ ⊤` smoothness in `(θ, x, s, c)` and `2π`-periodicity in `θ` and `x`,
2. Uniform-in-`(N, θ, x)` `C^k` bounds (`Bφ₁ = O(η^2)`, `Bs₁ = O(μ_N)`, `Rφ₁, Rs₁ = O(η^7)`,
   `Δφ₁, Δs₁ = O(η)` where `η = ((2N)⁻¹)^13` and `μ_N = ((2N)⁻¹)^30`),
3. Uniform convergence of `2π * Bs₁(s, c) / μ_N → F_alt c s` with all `(k, l)` mixed
   `(s, c)`-derivatives on `U_s ×ˢ U_c`,
4. Exact pushforward to `CollarGeometry.collarDrift1` with `0 < r < 1/4` and `φ' = 1 / r`! -/
theorem system1_averaged_package {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) :
    let R₀ : ℝ := 1 / 168
    let c₀ : ℝ := SeriesLimits.c_star_alt
    let δ : ℝ := radQ R₀ 8 / 4
    let U_s : Set ℝ := Ioo (s₀ - δ) (s₀ + δ)
    let U_c : Set ℝ := Ioo (c₀ - δ) (c₀ + δ)
    let η : ℕ → ℝ := fun N => ((2 * (N : ℝ))⁻¹) ^ 13
    ∃ N₀ : ℕ, 20 ≤ N₀ ∧
      ∃ (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
        (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
        (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ),
      -- (1) Joint C^∞ smoothness and 2π-periodicity in θ and x
      (∀ N ≥ N₀,
        let Dom4 : Set (EuclideanSpace ℝ (Fin 4)) := {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c}
        let Dom2 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c}
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Δφ N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Δs N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Rφ N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Rs N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) => Bφ N (p.ofLp 0) (p.ofLp 1)) Dom2 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) => Bs N (p.ofLp 0) (p.ofLp 1)) Dom2 ∧
        (∀ θ x s c, Δφ N (θ + 2 * Real.pi) x s c = Δφ N θ x s c ∧ Δφ N θ (x + 2 * Real.pi) s c = Δφ N θ x s c) ∧
        (∀ θ x s c, Δs N (θ + 2 * Real.pi) x s c = Δs N θ x s c ∧ Δs N θ (x + 2 * Real.pi) s c = Δs N θ x s c) ∧
        (∀ θ x s c, Rφ N (θ + 2 * Real.pi) x s c = Rφ N θ x s c ∧ Rφ N θ (x + 2 * Real.pi) s c = Rφ N θ x s c) ∧
        (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c)) ∧
      -- (2) Uniform-in-(N, θ, x) C^k bounds
      (∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
        (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (η N) ^ 2 ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
        (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * η N ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * η N ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (η N) ^ 7 ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (η N) ^ 7)) ∧
      -- (3) C^{k, l} uniform convergence of 2π * Bs / μ_N → F_alt on U_s ×ˢ U_c
      (∀ k l : ℕ, TendstoUniformlyOn
        (fun (N : ℕ) (p : ℝ × ℝ) =>
          iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
        (fun p : ℝ × ℝ =>
          iteratedDeriv l (fun c => iteratedDeriv k (fun s => SeriesLimits.F_alt c s) p.1) p.2)
        atTop (U_s ×ˢ U_c)) ∧
      -- (4) Exact pushforward to CollarGeometry.collarDrift1
      (∀ N ≥ N₀, ∀ c ∈ U_c, ∀ {x s : ℝ → ℝ} {θ : ℝ}, s θ ∈ U_s →
        HasDerivAt x (2 * (N : ℝ) + s θ + Bφ N (s θ) c + Rφ N θ (x θ) (s θ) c) θ →
        HasDerivAt s (Bs N (s θ) c + Rs N θ (x θ) (s θ) c) θ →
        let φ_fn : ℝ → ℝ := fun t => x t + Δφ N t (x t) (s t) c
        let r_fn : ℝ → ℝ := fun t => (2 * (N : ℝ) + s t + Δs N t (x t) (s t) c)⁻¹
        0 < r_fn θ ∧ r_fn θ < 1 / 4 ∧
        HasDerivAt φ_fn (1 / r_fn θ) θ ∧
        HasDerivAt r_fn (collarDrift1 θ (φ_fn θ) (r_fn θ) c) θ) := by
  intro R₀ c₀ δ U_s U_c η
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; norm_num
  have hR₀_le : R₀ ≤ 1 / 168 := le_rfl
  have hr6_pos : 0 < radQ R₀ 6 := radQ_pos hR₀ (by omega)
  have hr6_le200 : radQ R₀ 6 ≤ 1 / 200 := by dsimp only [radQ, R₀]; norm_num
  have hs0_pos : 0 < s₀ := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs0_lt1 : s₀ < 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hr6_lt_half : radQ R₀ 6 < min s₀ (1 - s₀) / 2 := by
    rcases hs₀ with rfl | rfl <;> dsimp only [radQ, R₀] <;> norm_num
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hSys1_wnorm_le hs₀ c₀ hR₀ hR₀_le
  let C_v : ℝ := |c₀| + 1
  have hCv_nn : 0 ≤ C_v := by dsimp only [C_v]; positivity
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn 6 (by omega)
  obtain ⟨C_R, C_Δ, η₀_rem, hCR_nn, hCΔ_pos, hη₀_rem_pos, hrem_all⟩ :=
    norm_remPhi_remS_le (s₀ := s₀) (c₀ := c₀) (R₀ := R₀) hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn le_rfl zero_le_one
  obtain ⟨η₀_ck, hη₀_ck_pos, hCK_all⟩ :=
    avg_uniform_CK_bounds (s₀ := s₀) (c₀ := c₀) (R₀ := R₀) hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn le_rfl
  set η₀ : ℝ := min 1 (min η₀_rem η₀_ck)
  have hη₀_pos : 0 < η₀ := lt_min one_pos (lt_min hη₀_rem_pos hη₀_ck_pos)
  obtain ⟨N_eta, hN_eta⟩ := exists_nat_gt (1 / (2 * η₀))
  -- Uniform bound on F_altC and A2s_1 / μ_N on closedBall s₀ (radQ R₀ 6) × ball c₀ (radQ R₀ 6)!
  have hFalt_holo_s : ∀ c : ℂ, DifferentiableOn ℂ (fun s => F_altC c s) (ball (s₀ : ℂ) (radQ R₀ 6)) := fun c => by
    unfold F_altC
    exact (differentiableOn_const _).mul ((differentiableOn_const _).add
      ((differentiableOn_const _).div ((differentiableOn_const _).mul
        (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn)
        fun z hz => mul_ne_zero (by norm_num) (sin_pi_mul_ne_zero_closedBall hs₀ hr6_le200 (ball_subset_closedBall hz))))
  have hFalt_cont_s : ContinuousOn (fun s => ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / (4 * Complex.sin ((Real.pi : ℂ) * s)))
      (closedBall (s₀ : ℂ) (radQ R₀ 6)) :=
    continuousOn_const.div (continuousOn_const.mul (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
      fun z hz => mul_ne_zero (by norm_num) (sin_pi_mul_ne_zero_closedBall hs₀ hr6_le200 hz)
  obtain ⟨M_sin, hM_sin⟩ := (isCompact_closedBall (s₀ : ℂ) (radQ R₀ 6)).exists_bound_of_continuousOn hFalt_cont_s
  let M_F : ℝ := 2 * Real.pi * ((|c₀| + radQ R₀ 6) + max M_sin 0)
  have hMF_nn : 0 ≤ M_F := by dsimp only [M_F]; positivity
  have hFalt_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6), ‖F_altC c s‖ ≤ M_F := by
    intro s hs c hc
    have hc_le : ‖c‖ ≤ |c₀| + radQ R₀ 6 := by
      have h1 : ‖c - (c₀ : ℂ)‖ < radQ R₀ 6 := by simpa [mem_ball, dist_eq_norm] using hc
      have h2 := norm_add_le (c - (c₀ : ℂ)) (c₀ : ℂ)
      simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2; linarith
    have hs_le : ‖((Real.pi * Real.exp (-2) : ℝ) : ℂ) / (4 * Complex.sin ((Real.pi : ℂ) * s))‖ ≤ max M_sin 0 :=
      (hM_sin s (ball_subset_closedBall hs)).trans (le_max_left _ _)
    unfold F_altC
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hc_le hs_le)) (by positivity)
  have hA2_unif0 := sys1_drift_tendsto hs₀ c₀ (R_c := radQ R₀ 6)
    (closedBall_subset_ball (by dsimp only [radQ, R₀]; norm_num : radQ R₀ 6 < 1 / 168))
    (isCompact_closedBall (s₀ : ℂ) (radQ R₀ 6)) 0 0
  rw [Metric.tendstoUniformlyOn_iff] at hA2_unif0
  obtain ⟨N_a2, hN_a2⟩ := Filter.eventually_atTop.mp (hA2_unif0 1 one_pos)
  obtain ⟨N_alt_d, hN_alt_d⟩ := altSumN_differentiableOn hs0_pos hs0_lt1 hr6_pos hr6_lt_half
  let N₀ : ℕ := max (max 20 (max N_eta 1)) (max N_a2 N_alt_d)
  have hN₀_20 : 20 ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hη_pos : ∀ N ≥ N₀, 0 < η N := fun N hN => by
    have : 20 ≤ N := le_trans hN₀_20 hN; dsimp only [η]; positivity
  have hη_le1 : ∀ N ≥ N₀, η N ≤ 1 := fun N hN => by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_20 hN
    dsimp only [η]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hη_le : ∀ N ≥ N₀, η N ≤ η₀ := fun N hN => by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_20 hN
    have hN_eta_le : N_eta ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hN_gt : 1 / (2 * η₀) < (N : ℝ) := lt_of_lt_of_le hN_eta (by exact_mod_cast hN_eta_le)
    have hinv_le : (2 * (N : ℝ))⁻¹ ≤ η₀ := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : 0 < 2 * η₀)).mp hN_gt; linarith
    have hpow_le : η N ≤ (2 * (N : ℝ))⁻¹ := by
      dsimp only [η]
      simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹ by positivity)
        (inv_le_one_of_one_le₀ (by linarith)) (show 1 ≤ 13 by omega)
    exact hpow_le.trans hinv_le
  let h1 : ℕ → WPoly s₀ c₀ R₀ 1 := fun N => hSys1 (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le
  let v1 : ℕ → WPoly s₀ c₀ R₀ 0 := fun N => v2Sys1 (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le
  let Δφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (deltaPhi (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (deltaS (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Bφ : ℕ → ℝ → ℝ → ℝ := fun N s c =>
    (Bphi (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s : ℂ) (c : ℂ)).re
  let Bs_fn : ℕ → ℝ → ℝ → ℝ := fun N s c =>
    (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s : ℂ) (c : ℂ)).re
  let Rφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (remPhi (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (fun _ => 0) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (remS (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (fun _ => 0) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  have hmax_eq : ∀ N ≥ N₀, max N 20 = N := fun N hN => max_eq_left (le_trans hN₀_20 hN)
  have hmaxR : ∀ N ≥ N₀, ((max N 20 : ℕ) : ℝ) = (N : ℝ) := fun N hN => by exact_mod_cast hmax_eq N hN
  have hh_bd : ∀ N ≥ N₀, (h1 N).wnorm ≤ C₁ * η N := fun N hN => by
    have h := hC₁ (max N 20) (le_max_right _ _)
    rw [hmaxR N hN] at h; exact h
  have hv_bd : ∀ N ≥ N₀, (v1 N).wnorm ≤ C_v * (η N) ^ 2 := fun N hN => by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_20 hN
    have h1' : (v1 N).wnorm ≤ C_v * ((2 * (N : ℝ))⁻¹) ^ 30 := by
      have h := v2Sys1_wnorm_le (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le
      rw [hmaxR N hN] at h; exact h
    refine h1'.trans (mul_le_mul_of_nonneg_left ?_ hCv_nn)
    dsimp only [η]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hh0 : ∀ N, ∀ s c, (h1 N).coeff 0 0 s c = 0 := fun N s c =>
    hSys1_coeff_zero (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le 0 s c
  have hAs2_eq : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As 2).coeff 0 0 s' c' = A2s_1 N s' c' := by
    intro N hN s' hs' c' hc'
    have h2ex := avgStage_two_As_exact (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)
      (fun n s'' c'' => hSys1_coeff_zero (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le n s'' c'') hs' hc'
    rw [h2ex]
    have hw := hSys1_wronskian_sum (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le
      (show radQ R₀ 1 < R₀ from by unfold radQ; linarith)
      (ball_subset_ball (radQ_anti hR₀ (show 1 ≤ 6 by omega)) hs') (c := c')
    dsimp only [h1, v1] at hw ⊢
    rw [hw]
    unfold v2Sys1 WPoly.ofHolo0 A2s_1
    simp only [and_self, ↓reduceIte]
    rw [hmax_eq N hN]; ring
  have hA2s_bd : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ‖A2s_1 N s' c'‖ ≤ ((M_F + 1) / (2 * Real.pi)) * muN N := by
    intro N hN s' hs' c' hc'
    have hNa2 : N_a2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hmu_pos : 0 < muN N := by have : 20 ≤ N := le_trans hN₀_20 hN; dsimp only [muN]; positivity
    have h1' := hN_a2 N hNa2 (s', c') ⟨ball_subset_closedBall hs', hc'⟩
    simp only [iteratedDeriv_zero] at h1'
    rw [dist_comm, dist_eq_norm] at h1'
    have htri := norm_add_le (2 * (Real.pi : ℂ) * A2s_1 N s' c' / (muN N : ℂ) - F_altC c' s') (F_altC c' s')
    simp only [sub_add_cancel] at htri
    have hbd_sc : ‖2 * (Real.pi : ℂ) * A2s_1 N s' c' / (muN N : ℂ)‖ ≤ M_F + 1 := by
      linarith [hFalt_bd s' hs' c' hc']
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos,
      div_le_iff₀ hmu_pos] at hbd_sc
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos]; linarith
  have hBs_tail_bd : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ‖Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' - A2s_1 N s' c'‖ ≤ 4 * C6 * (η N) ^ 3 := by
    intro N hN s' hs' c' hc'
    rw [← hAs2_eq N hN s' hs' c' hc']
    have hC6 := hC6_all (max N 20) (h1 N) (v1 N) (hη_pos N hN).le (hh_bd N hN) (hv_bd N hN)
    have h1_ex := avgStage_one_exact (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (hh0 N)
    have hmono1 := avgStage_coeff_mono (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (show 1 ≤ 6 by omega) (by omega) 1 le_rfl
    have hA1s_0 : ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As 1).coeff 0 0 s' c' = 0 := by
      rw [congrFun (congrFun (congrFun (congrFun hmono1.2.2.2 0) 0) s') c']; exact h1_ex.1 0 0 s' c'
    unfold Bs
    have hIcc : Finset.Icc 1 6 = insert 1 (insert 2 (Finset.Icc 3 6)) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), hA1s_0, zero_add, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.Icc 3 6, ‖((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As q).coeff 0 0 s' c'‖
        ≤ ∑ _q ∈ Finset.Icc 3 6, (C6 * (η N) ^ 3) := Finset.sum_le_sum fun q hq => by
          have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
          have hev := WPoly.norm_eval_le ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As q) le_rfl 0 (φ := 0) (by simp) hs' hc'
          rw [(avgStage_A_eval_eq_coeff00 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) 6 (by omega) q _ _ _ _).2] at hev
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
          exact hev.trans ((hC6 q).2.2.2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (hη_pos N hN).le (hη_le1 N hN) hq3) (by linarith)))
      _ = 4 * C6 * (η N) ^ 3 := by rw [Finset.sum_const, show (Finset.Icc 3 6).card = 4 by decide, nsmul_eq_mul]; ring
  have hη3_le_mu : ∀ N ≥ N₀, (η N) ^ 3 ≤ muN N := fun N hN => by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_20 hN
    dsimp only [η, muN]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hδ_lt_half : δ < radQ R₀ 8 / 2 := by
    have := radQ_pos hR₀ (show 8 ≤ 11 by omega); dsimp only [δ]; linarith
  have hUs_sub_half : U_s ⊆ Ioo (s₀ - radQ R₀ 8 / 2) (s₀ + radQ R₀ 8 / 2) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hUc_sub_half : U_c ⊆ Ioo (c₀ - radQ R₀ 8 / 2) (c₀ + radQ R₀ 8 / 2) := fun c hc =>
    ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hUs_ball : ∀ s ∈ U_s, (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) := fun s hs => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have := radQ_pos hR₀ (show 8 ≤ 11 by omega); exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hUc_ball : ∀ c ∈ U_c, (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := fun c hc => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have := radQ_pos hR₀ (show 8 ≤ 11 by omega); exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  refine ⟨N₀, hN₀_20, Δφ, Δs, Bφ, Bs_fn, Rφ, Rs, ?_, ?_, ?_, ?_⟩
  · -- (1) Joint C^∞ smoothness and 2π-periodicity
    intro N hN
    have hremN := hrem_all (max N 20) (h1 N) (v1 N) (fun _ => 0) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hh_bd N hN) (hv_bd N hN) (fun _ _ => by simp)
    have hjoint := joint_contDiffOn_avg_objects (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (fun _ => 0)
      (differentiableOn_const 0)
      (fun θ x s c hs hc => (hremN θ (φ := (x : ℂ)) (by simp) hs hc).2.2.1)
      (fun θ x s c hs hc => by
        have hlb := (hremN θ (φ := (x : ℂ)) (by simp) hs hc).2.2.2.1
        intro h0; rw [h0, norm_zero] at hlb; linarith)
    have hDom4_sub : {p : EuclideanSpace ℝ (Fin 4) | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c} ⊆
        {p : EuclideanSpace ℝ (Fin 4) | p.ofLp 2 ∈ Ioo (s₀ - radQ R₀ 8) (s₀ + radQ R₀ 8) ∧
          p.ofLp 3 ∈ Ioo (c₀ - radQ R₀ 8) (c₀ + radQ R₀ 8)} := fun p hp => by
      have := radQ_pos hR₀ (show 8 ≤ 11 by omega)
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hdiff2 := differentiableOn_Bphi_Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)
    have hC6 := hC6_all (max N 20) (h1 N) (v1 N) (hη_pos N hN).le (hh_bd N hN) (hv_bd N hN)
    have hB_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bphi (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c‖ ≤ 6 * C6 ∧
        ‖Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c‖ ≤ 6 * C6 := fun s hs c hc => by
      constructor
      · unfold Bphi; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).Aφ q) le_rfl 0 (φ := 0) (by simp) hs hc
              rw [(avgStage_A_eval_eq_coeff00 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) 6 (by omega) q _ _ _ _).1] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.1.trans (by
                have := pow_le_one₀ (hη_pos N hN).le (hη_le1 N hN) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
      · unfold Bs; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As q) le_rfl 0 (φ := 0) (by simp) hs hc
              rw [(avgStage_A_eval_eq_coeff00 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) 6 (by omega) q _ _ _ _).2] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.2.trans (by
                have := pow_le_one₀ (hη_pos N hN).le (hη_le1 N hN) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
    have hDom2_sub : {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c} ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ Ioo (s₀ - radQ R₀ 6 / 2) (s₀ + radQ R₀ 6 / 2) ∧
          p.ofLp 1 ∈ Ioo (c₀ - radQ R₀ 6 / 2) (c₀ + radQ R₀ 6 / 2)} := fun p hp => by
      have hle : radQ R₀ 8 ≤ radQ R₀ 6 := radQ_anti hR₀ (by omega)
      have := radQ_pos hR₀ (show 8 ≤ 11 by omega)
      exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
    have hcd_Bφ := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).1) (fun s hs => (hdiff2.2 s hs).1)
      (fun s hs c hc => (hB_bd s hs c hc).1)).1.mono hDom2_sub
    have hcd_Bs := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).2) (fun s hs => (hdiff2.2 s hs).2)
      (fun s hs c hc => (hB_bd s hs c hc).2)).1.mono hDom2_sub
    refine ⟨hjoint.1.mono hDom4_sub, hjoint.2.1.mono hDom4_sub, hjoint.2.2.1.mono hDom4_sub,
      hjoint.2.2.2.mono hDom4_sub, hcd_Bφ, hcd_Bs, ?_, ?_, ?_, ?_⟩
    · intro θ x s c; dsimp only [Δφ]
      have hper := deltaPhi_periodic (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2]⟩
    · intro θ x s c; dsimp only [Δs]
      have hper := deltaS_periodic (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2]⟩
    · intro θ x s c; dsimp only [Rφ]
      have hper := remPhi_remS_periodic (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (fun _ => 0) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2.1]⟩
    · intro θ x s c; dsimp only [Rs]
      have hper := remPhi_remS_periodic (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (fun _ => 0) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.2.2.1], by push_cast; rw [hper.2.2.2]⟩
  · -- (2) Uniform-in-(N, θ, x) C^k bounds (including Bs = O_{C^k}(μ_N)!)
    intro k
    obtain ⟨C_B, _, C_Δk, C_Rk, hCB, _, hCΔk, hCRk, hck⟩ := hCK_all k
    let C_Bs_k : ℝ := (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * ((M_F + 1) / (2 * Real.pi) + 4 * C6) / (radQ R₀ 6 / 2) ^ k
    refine ⟨max (max (max C_B C_Bs_k) C_Δk) C_Rk, by positivity, fun N hN => ?_⟩
    have hckN := hck (max N 20) (h1 N) (v1 N) (fun _ => 0) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_right _ _))) (hη_le1 N hN)
      (hh0 N) (hh_bd N hN) (hv_bd N hN) (differentiableOn_const 0) (fun _ _ => by simp)
    have hdiff2 := differentiableOn_Bphi_Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)
    have hBs_mu_bd : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c'‖ ≤ ((M_F + 1) / (2 * Real.pi) + 4 * C6) * muN N :=
      fun s' hs' c' hc' => by
      have htri := norm_add_le (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' - A2s_1 N s' c') (A2s_1 N s' c')
      simp only [sub_add_cancel] at htri
      have ht := (hBs_tail_bd N hN s' hs' c' hc').trans (mul_le_mul_of_nonneg_left (hη3_le_mu N hN) (by positivity))
      linarith [hA2s_bd N hN s' hs' c' hc']
    have h2_Bs := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by
      have : 0 ≤ muN N := by dsimp only [muN]; positivity
      positivity) (fun c hc => (hdiff2.1 c hc).2) (fun s hs => (hdiff2.2 s hs).2) hBs_mu_bd).2 k
    constructor
    · intro p hp0 hp1
      have hp_in6 : p.ofLp 0 ∈ Ioo (s₀ - radQ R₀ 6 / 2) (s₀ + radQ R₀ 6 / 2) ∧
          p.ofLp 1 ∈ Ioo (c₀ - radQ R₀ 6 / 2) (c₀ + radQ R₀ 6 / 2) := by
        have h1 : s₀ - δ < p.ofLp 0 := hp0.1; have h2' : p.ofLp 0 < s₀ + δ := hp0.2
        have h3 : c₀ - δ < p.ofLp 1 := hp1.1; have h4 : p.ofLp 1 < c₀ + δ := hp1.2
        dsimp only [δ, radQ, R₀] at h1 h2' h3 h4 ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hBφ_k := (hckN.1 p (hUs_sub_half hp0) (hUc_sub_half hp1)).1
      have hBs_k : ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs_fn N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_Bs_k * muN N :=
        (h2_Bs p hp_in6).trans_eq (by dsimp only [C_Bs_k]; rw [min_self]; ring)
      exact ⟨hBφ_k.trans (mul_le_mul_of_nonneg_right
              (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (by positivity)),
             hBs_k.trans (mul_le_mul_of_nonneg_right
              (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (by dsimp only [muN]; positivity))⟩
    · intro θ p hp1 hp2
      have h3 := hckN.2 θ p (hUs_sub_half hp1) (hUc_sub_half hp2)
      exact ⟨h3.1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),
             h3.2.1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),
             h3.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
             h3.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · -- (3) C^{k, l} uniform convergence of 2π * Bs / μ_N → F_alt on U_s ×ˢ U_c
    intro k l
    let K_s : Set ℂ := Complex.ofReal '' Icc (s₀ - δ) (s₀ + δ)
    have hK_comp : IsCompact K_s := isCompact_Icc.image Complex.continuous_ofReal
    have hK_sub : K_s ⊆ ball (s₀ : ℂ) (1 / 168) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : s₀ - δ ≤ s := hs.1; have h2' : s ≤ s₀ + δ := hs.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hsys1 := sys1_drift_tendsto hs₀ c₀ (R_c := radQ R₀ 8) hK_sub hK_comp k l
    let C_tail : ℝ := (l.factorial : ℝ) * (k.factorial : ℝ) * (2 * Real.pi * (4 * C6)) /
      ((radQ R₀ 6 / 2) ^ l * (radQ R₀ 6 / 2) ^ k)
    have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
    rw [Metric.tendstoUniformlyOn_iff] at hsys1 ⊢
    intro ε hε
    obtain ⟨N_tail, hN_tail⟩ := exists_nat_gt (C_tail / (ε / 2))
    filter_upwards [hsys1 (ε / 2) (half_pos hε), Filter.eventually_ge_atTop (max N₀ (max N_tail 1))] with N h1_unif hN p hp
    have hN_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN20 : 20 ≤ N := le_trans hN₀_20 hN_N0
    have hN_alt : N_alt_d ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_N0
    have hN_gt : C_tail / (ε / 2) < (N : ℝ) :=
      lt_of_lt_of_le hN_tail (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    rcases hp with ⟨hps, hpc⟩
    have hp1_K : (p.1 : ℂ) ∈ K_s := ⟨p.1, ⟨hps.1.le, hps.2.le⟩, rfl⟩
    have hp2_ball : (p.2 : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := hUc_ball p.2 hpc
    have hdist1 : ‖iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_altC c s) (p.1 : ℂ)) (p.2 : ℂ)‖ < ε / 2 := by
      have h := h1_unif ((p.1 : ℂ), (p.2 : ℂ)) ⟨hp1_K, hp2_ball⟩
      rwa [dist_comm, dist_eq_norm] at h
    have hBs_holo := differentiableOn_Bphi_Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)
    have hC6 := hC6_all (max N 20) (h1 N) (v1 N) (hη_pos N hN_N0).le (hh_bd N hN_N0) (hv_bd N hN_N0)
    have hmu_pos : 0 < muN N := by dsimp only [muN]; positivity
    have hBs_real_eq : ∀ s' c' : ℝ, (s' : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6) → (c' : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6) →
        (2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ)).im = 0 := by
      intro s' c' hs' hc'
      have him : (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ)).im = 0 := by
        unfold Bs; rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [← (avgStage_A_eval_eq_coeff00 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) 6 (by omega) q 0 0 (s' : ℂ) (c' : ℂ)).2]
        exact WPoly.eval_im_eq_zero _ 0 0 s' c' hs' hc'
      have h1' : (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ)) =
          ((Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [h1']
      have h2' : 2 * (Real.pi : ℂ) * ((Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ)).re : ℂ) / (muN N : ℂ) =
          (((2 * Real.pi * (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ)).re / muN N) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h2', Complex.ofReal_im]
    have hBs_re_simp : ∀ s' c' : ℝ,
        2 * Real.pi * Bs_fn N s' c' / muN N =
        (2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ)).re := by
      intro s' c'; dsimp only [Bs_fn]
      have h1' : (2 * (Real.pi : ℂ) / (muN N : ℂ)) = (((2 * Real.pi / muN N : ℝ) : ℂ)) := by push_cast; rfl
      rw [show 2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ) =
        (((2 * Real.pi / muN N : ℝ) : ℂ)) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (s' : ℂ) (c' : ℂ) by
          rw [← h1']; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hBs_bd6 : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' / (muN N : ℂ)‖ ≤
        2 * Real.pi * (6 * C6) / muN N := fun s' hs' c' hc' => by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
      have hsum6 : ‖Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c'‖ ≤ 6 * C6 := by
        unfold Bs; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N)).As q) le_rfl 0 (φ := 0) (by simp) hs' hc'
              rw [(avgStage_A_eval_eq_coeff00 (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) 6 (by omega) q _ _ _ _).2] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.2.trans (by
                have := pow_le_one₀ (hη_pos N hN_N0).le (hη_le1 N hN_N0) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum6 (by positivity)) hmu_pos.le
    have hp1_ball6 : (p.1 : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6 / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : s₀ - δ < p.1 := hps.1; have h2' : p.1 < s₀ + δ := hps.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hp2_ball6 : (p.2 : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6 / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : c₀ - δ < p.2 := hpc.1; have h2' : p.2 < c₀ + δ := hpc.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hBs_real_deriv : iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs_fn N s c / muN N) p.1) p.2 =
        (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ)).re := by
      simp_rw [hBs_re_simp]
      exact real_mixed_iteratedDeriv_eq_re (by positivity)
        (fun c' hc' => ((differentiableOn_const _).mul (hBs_holo.1 c' hc').2).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hBs_holo.2 s' hs').2).div_const _)
        hBs_bd6 hBs_real_eq k l (ball_subset_ball (half_lt_self hr6_pos).le hp1_ball6)
        (ball_subset_ball (half_lt_self hr6_pos).le hp2_ball6)
    have hF_real_deriv : iteratedDeriv l (fun c => iteratedDeriv k (fun s => SeriesLimits.F_alt c s) p.1) p.2 =
        (iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_altC c s) (p.1 : ℂ)) (p.2 : ℂ)).re := by
      have hre : ∀ s' c' : ℝ, SeriesLimits.F_alt c' s' = (F_altC (c' : ℂ) (s' : ℂ)).re := fun s' c' => by
        rw [F_altC_ofReal, Complex.ofReal_re]
      simp_rw [hre]
      exact real_mixed_iteratedDeriv_eq_re hMF_nn
        (fun c' _ => hFalt_holo_s c')
        (fun s' _ => (differentiableOn_const _).mul (differentiableOn_id.add (differentiableOn_const _)))
        hFalt_bd (fun s' c' _ _ => by rw [F_altC_ofReal, Complex.ofReal_im])
        k l (ball_subset_ball (half_lt_self hr6_pos).le hp1_ball6)
        (ball_subset_ball (half_lt_self hr6_pos).le hp2_ball6)
    -- Bound mixed partial derivative of 2π * (Bs - A2s_1) / μ_N by C_tail / N < ε / 2!
    have hA2s_holo_s : ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6), DifferentiableOn ℂ (fun s' => A2s_1 N s' c') (ball (s₀ : ℂ) (radQ R₀ 6)) := by
      intro c' _
      unfold A2s_1
      have hr_d := differentiableOn_rC (by omega : 1 ≤ N) hs₀ ((radQ_le_R₀ hR₀ 6).trans hR₀_le)
      exact ((differentiableOn_const c').mul (hr_d.pow 30)).neg.sub
        (((differentiableOn_const _).mul (hr_d.pow 30)).mul (hN_alt_d N hN_alt))
    have hA2s_holo_c : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), DifferentiableOn ℂ (fun c' => A2s_1 N s' c') (ball (c₀ : ℂ) (radQ R₀ 6)) := by
      intro s' _; unfold A2s_1
      exact (differentiableOn_id.mul (differentiableOn_const _)).neg.sub (differentiableOn_const _)
    have hdiff_tail : ‖iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
        iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ)‖ < ε / 2 := by
      have hsub_bd : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
          ‖2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' / (muN N : ℂ) -
            2 * (Real.pi : ℂ) * A2s_1 N s' c' / (muN N : ℂ)‖ ≤
            2 * Real.pi * (4 * C6) / (N : ℝ) := fun s' hs' c' hc' => by
        have hrew : 2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' / (muN N : ℂ) -
            2 * (Real.pi : ℂ) * A2s_1 N s' c' / (muN N : ℂ) =
            (2 * (Real.pi : ℂ) / (muN N : ℂ)) * (Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' - A2s_1 N s' c') := by ring
        rw [hrew, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
        have hratio : (η N) ^ 3 / muN N ≤ 1 / (N : ℝ) := by
          have hN20' : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
          have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have h39 : (η N) ^ 3 / muN N = ((2 * (N : ℝ))⁻¹) ^ 9 := by
            dsimp only [η, muN]; rw [← pow_mul]
            have hne : ((2 * (N : ℝ))⁻¹) ^ 30 ≠ 0 := by positivity
            rw [show (13 * 3 : ℕ) = 30 + 9 by norm_num, pow_add, mul_div_cancel_left₀ _ hne]
          rw [h39]
          have h1' : ((2 * (N : ℝ))⁻¹) ^ 9 ≤ (2 * (N : ℝ))⁻¹ := by
            simpa using pow_le_pow_of_le_one (by positivity) hρ_le1 (show 1 ≤ 9 by omega)
          have h2' : (2 * (N : ℝ))⁻¹ ≤ 1 / (N : ℝ) := by
            rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          exact h1'.trans h2'
        calc (2 * Real.pi / muN N) * ‖Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s' c' - A2s_1 N s' c'‖
            ≤ (2 * Real.pi / muN N) * (4 * C6 * (η N) ^ 3) :=
              mul_le_mul_of_nonneg_left (hBs_tail_bd N hN_N0 s' hs' c' hc') (by positivity)
          _ = 2 * Real.pi * (4 * C6) * ((η N) ^ 3 / muN N) := by ring
          _ ≤ 2 * Real.pi * (4 * C6) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 2 * Real.pi * (4 * C6) / (N : ℝ) := by ring
      have hpd := norm_mixed_iteratedDeriv_sub_le hr6_pos (by positivity)
        (fun c' hc' => ((differentiableOn_const _).mul (hBs_holo.1 c' hc').2).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hBs_holo.2 s' hs').2).div_const _)
        (fun c' hc' => ((differentiableOn_const _).mul (hA2s_holo_s c' hc')).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hA2s_holo_c s' hs')).div_const _)
        ⟨2 * Real.pi * (6 * C6) / muN N, by positivity, hBs_bd6⟩
        ⟨M_F + 1, by positivity, fun s' hs' c' hc' => by
          change ‖2 * (Real.pi : ℂ) * A2s_1 N s' c' / (muN N : ℂ)‖ ≤ M_F + 1
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
          have := hA2s_bd N hN_N0 s' hs' c' hc'
          calc 2 * Real.pi * ‖A2s_1 N s' c'‖ / muN N
              ≤ 2 * Real.pi * (((M_F + 1) / (2 * Real.pi)) * muN N) / muN N := by gcongr
            _ = M_F + 1 := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hmu_pos]⟩
        hsub_bd k l hp1_ball6 hp2_ball6
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc _ ≤ (l.factorial : ℝ) * (k.factorial : ℝ) * (2 * Real.pi * (4 * C6) / (N : ℝ)) /
              ((radQ R₀ 6 / 2) ^ l * (radQ R₀ 6 / 2) ^ k) := hpd
        _ = C_tail / (N : ℝ) := by dsimp only [C_tail]; ring
        _ < ε / 2 := (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ (half_pos hε)).mp hN_gt |>.trans_eq (mul_comm _ _))
    rw [dist_comm, dist_eq_norm, hBs_real_deriv, hF_real_deriv, Real.norm_eq_abs, ← Complex.sub_re]
    have hre_le := Complex.abs_re_le_norm
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
       iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_altC c s) (p.1 : ℂ)) (p.2 : ℂ))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * Bs (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ))
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ))
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_altC c s) (p.1 : ℂ)) (p.2 : ℂ))
    linarith
  · -- (4) Exact pushforward to CollarGeometry.collarDrift1
    intro N hN c hc x s θ hs hx_ode hs_ode
    have hremN := hrem_all (max N 20) (h1 N) (v1 N) (fun _ => 0) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hh_bd N hN) (hv_bd N hN) (fun _ _ => by simp)
    have hhs : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) := hUs_ball (s θ) hs
    have hhc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := hUc_ball c hc
    have hr := hremN θ (φ := (x θ : ℂ)) (by simp) hhs hhc
    have hdet_ne : detDW (max N 20) hs₀ hR₀ hR₀_le (h1 N) (v1 N) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ≠ 0 := by
      intro h0; have := hr.2.2.2.1; rw [h0, norm_zero] at this; linarith
    have hmax := hmaxR N hN
    have hres := sys1_real_collar_ode (max N 20) (le_max_right _ _) hs₀ c₀ hR₀ hR₀_le c hhc hhs hr.2.2.1 hdet_ne
      (by simpa [Bφ, Rφ, hmax] using hx_ode) (by simpa [Bs_fn, Rs] using hs_ode)
    simpa [Δφ, Δs, hmax] using hres

/-- **Packaged System 2 Order-6 Averaged Real ODE System**:
For `s₀ = 13 / 14`, `c₀ = c_star_cot`, `R₀ = 1 / 168`, `δ_s = δ_c = radQ R₀ 8 / 4`,
produces `N₀ ≥ 40` and for every `N ≥ N₀` the real functions `Δφ₂, Δs₂, Bφ₂, Bs₂, Rφ₂, Rs₂`
satisfying:
1. Joint `ContDiffOn ℝ ⊤` smoothness in `(θ, x, s, c)` and `2π`-periodicity in `θ` and `x`,
2. Uniform-in-`(N, θ, x)` `C^k` bounds (`Bφ₂ = O(η^2)`, `Bs₂ = O(μ_N)`, `Rφ₂, Rs₂ = O(η^7)`,
   `Δφ₂, Δs₂ = O(η)` where `η = ((2N)⁻¹)^13` and `μ_N = ((2N)⁻¹)^30`),
3. Uniform convergence of `2π * Bs₂(s, c) / μ_N → F_cot c s` with all `(k, l)` mixed
   `(s, c)`-derivatives on `U_s ×ˢ U_c`,
4. Exact pushforward to `CollarGeometry.collarDrift2` with `0 < r < 1/4` and
   `φ' = 1 / r + r¹¹⁹ / (HopfPoly.hbVal r)²`! -/
theorem system2_averaged_package :
    let s₀ : ℝ := 13 / 14
    let R₀ : ℝ := 1 / 168
    let c₀ : ℝ := SeriesLimits6a.c_star_cot
    let δ : ℝ := radQ R₀ 8 / 4
    let U_s : Set ℝ := Ioo (s₀ - δ) (s₀ + δ)
    let U_c : Set ℝ := Ioo (c₀ - δ) (c₀ + δ)
    let η : ℕ → ℝ := fun N => ((2 * (N : ℝ))⁻¹) ^ 13
    ∃ N₀ : ℕ, 40 ≤ N₀ ∧
      ∃ (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
        (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
        (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ),
      -- (1) Joint C^∞ smoothness and 2π-periodicity in θ and x
      (∀ N ≥ N₀,
        let Dom4 : Set (EuclideanSpace ℝ (Fin 4)) := {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c}
        let Dom2 : Set (EuclideanSpace ℝ (Fin 2)) := {p | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c}
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Δφ N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Δs N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Rφ N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => Rs N (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) => Bφ N (p.ofLp 0) (p.ofLp 1)) Dom2 ∧
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) => Bs N (p.ofLp 0) (p.ofLp 1)) Dom2 ∧
        (∀ θ x s c, Δφ N (θ + 2 * Real.pi) x s c = Δφ N θ x s c ∧ Δφ N θ (x + 2 * Real.pi) s c = Δφ N θ x s c) ∧
        (∀ θ x s c, Δs N (θ + 2 * Real.pi) x s c = Δs N θ x s c ∧ Δs N θ (x + 2 * Real.pi) s c = Δs N θ x s c) ∧
        (∀ θ x s c, Rφ N (θ + 2 * Real.pi) x s c = Rφ N θ x s c ∧ Rφ N θ (x + 2 * Real.pi) s c = Rφ N θ x s c) ∧
        (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c)) ∧
      -- (2) Uniform-in-(N, θ, x) C^k bounds
      (∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
        (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (η N) ^ 2 ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
        (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * η N ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * η N ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (η N) ^ 7 ∧
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (η N) ^ 7)) ∧
      -- (3) C^{k, l} uniform convergence of 2π * Bs / μ_N → F_cot on U_s ×ˢ U_c
      (∀ k l : ℕ, TendstoUniformlyOn
        (fun (N : ℕ) (p : ℝ × ℝ) =>
          iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
        (fun p : ℝ × ℝ =>
          iteratedDeriv l (fun c => iteratedDeriv k (fun s => SeriesLimits6a.F_cot c s) p.1) p.2)
        atTop (U_s ×ˢ U_c)) ∧
      -- (4) Exact pushforward to CollarGeometry.collarDrift2
      (∀ N ≥ N₀, ∀ c ∈ U_c, ∀ {x s : ℝ → ℝ} {θ : ℝ}, s θ ∈ U_s →
        HasDerivAt x (2 * (N : ℝ) + s θ + Bφ N (s θ) c + Rφ N θ (x θ) (s θ) c) θ →
        HasDerivAt s (Bs N (s θ) c + Rs N θ (x θ) (s θ) c) θ →
        let φ_fn : ℝ → ℝ := fun t => x t + Δφ N t (x t) (s t) c
        let r_fn : ℝ → ℝ := fun t => (2 * (N : ℝ) + s t + Δs N t (x t) (s t) c)⁻¹
        0 < r_fn θ ∧ r_fn θ < 1 / 4 ∧
        HasDerivAt φ_fn (1 / r_fn θ + (r_fn θ) ^ 119 / (HopfPoly.hbVal (r_fn θ)) ^ 2) θ ∧
        HasDerivAt r_fn (collarDrift2 θ (φ_fn θ) (r_fn θ) c) θ) := by
  intro s₀ R₀ c₀ δ U_s U_c η
  have hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14 := Or.inl rfl
  have hR₀ : 0 < R₀ := by dsimp only [R₀]; norm_num
  have hR₀_le : R₀ ≤ 1 / 168 := le_rfl
  have hr6_pos : 0 < radQ R₀ 6 := radQ_pos hR₀ (by omega)
  have hr6_le200 : radQ R₀ 6 ≤ 1 / 200 := by dsimp only [radQ, R₀]; norm_num
  have hs0_pos : 0 < s₀ := by dsimp only [s₀]; norm_num
  have hs0_lt1 : s₀ < 1 := by dsimp only [s₀]; norm_num
  have hr6_lt_half : radQ R₀ 6 < min s₀ (1 - s₀) / 2 := by dsimp only [s₀, radQ, R₀]; norm_num
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hSys2_wnorm_le c₀ hR₀ hR₀_le
  let C_v : ℝ := 2 * (|c₀| + 1)
  have hCv_nn : 0 ≤ C_v := by dsimp only [C_v]; positivity
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn 6 (by omega)
  obtain ⟨C_R, C_Δ, η₀_rem, hCR_nn, hCΔ_pos, hη₀_rem_pos, hrem_all⟩ :=
    norm_remPhi_remS_le (s₀ := s₀) (c₀ := c₀) (R₀ := R₀) hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn zero_le_one zero_le_one
  obtain ⟨η₀_ck, hη₀_ck_pos, hCK_all⟩ :=
    avg_uniform_CK_bounds (s₀ := s₀) (c₀ := c₀) (R₀ := R₀) hs₀ hR₀ hR₀_le hC₁_pos.le hCv_nn zero_le_one
  set η₀ : ℝ := min 1 (min η₀_rem η₀_ck)
  have hη₀_pos : 0 < η₀ := lt_min one_pos (lt_min hη₀_rem_pos hη₀_ck_pos)
  obtain ⟨N_eta, hN_eta⟩ := exists_nat_gt (1 / (2 * η₀))
  have hFcot_holo_s : ∀ c : ℂ, DifferentiableOn ℂ (fun s => F_cotC c s) (ball (s₀ : ℂ) (radQ R₀ 6)) := fun c => by
    unfold F_cotC
    exact (differentiableOn_const _).mul ((differentiableOn_const _).add
      ((((differentiableOn_const _).mul
        ((Complex.differentiable_cos.comp (differentiable_id.const_mul _)).differentiableOn.div
          (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn
          fun z hz => sin_pi_mul_ne_zero_closedBall hs₀ hr6_le200 (ball_subset_closedBall hz))).add
        (differentiableOn_const _)).div_const _))
  have hFcot_cont_s : ContinuousOn (fun s => ((Real.pi * Real.exp (-2) : ℂ) *
      (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) + (C0_const : ℂ)) / 4)
      (closedBall (s₀ : ℂ) (radQ R₀ 6)) :=
    ((continuousOn_const.mul ((Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div
      (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
      fun z hz => sin_pi_mul_ne_zero_closedBall hs₀ hr6_le200 hz)).add continuousOn_const).div_const _
  obtain ⟨M_cot, hM_cot⟩ := (isCompact_closedBall (s₀ : ℂ) (radQ R₀ 6)).exists_bound_of_continuousOn hFcot_cont_s
  let M_F : ℝ := 2 * Real.pi * ((|c₀| + radQ R₀ 6) + max M_cot 0)
  have hMF_nn : 0 ≤ M_F := by dsimp only [M_F]; positivity
  have hFcot_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6), ‖F_cotC c s‖ ≤ M_F := by
    intro s hs c hc
    have hc_le : ‖-c‖ ≤ |c₀| + radQ R₀ 6 := by
      rw [norm_neg]
      have h1 : ‖c - (c₀ : ℂ)‖ < radQ R₀ 6 := by simpa [mem_ball, dist_eq_norm] using hc
      have h2 := norm_add_le (c - (c₀ : ℂ)) (c₀ : ℂ)
      simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2; linarith
    have hs_le : ‖((Real.pi * Real.exp (-2) : ℂ) *
        (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) + (C0_const : ℂ)) / 4‖ ≤ max M_cot 0 :=
      (hM_cot s (ball_subset_closedBall hs)).trans (le_max_left _ _)
    unfold F_cotC
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hc_le hs_le)) (by positivity)
  have hA2_unif0 := sys2_drift_tendsto c₀ (R_c := radQ R₀ 6)
    (closedBall_subset_ball (by dsimp only [radQ, R₀]; norm_num : radQ R₀ 6 < 1 / 168))
    (isCompact_closedBall (s₀ : ℂ) (radQ R₀ 6)) 0 0
  rw [Metric.tendstoUniformlyOn_iff] at hA2_unif0
  obtain ⟨N_a2, hN_a2⟩ := Filter.eventually_atTop.mp (hA2_unif0 1 one_pos)
  obtain ⟨N_sng_d, hN_sng_d⟩ := singleSumN_differentiableOn hs0_pos hs0_lt1 hr6_pos hr6_lt_half
  let N₀ : ℕ := max (max 40 (max N_eta 1)) (max N_a2 N_sng_d)
  have hN₀_40 : 40 ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hη_pos : ∀ N ≥ N₀, 0 < η N := fun N hN => by
    have : 40 ≤ N := le_trans hN₀_40 hN; dsimp only [η]; positivity
  have hη_le1 : ∀ N ≥ N₀, η N ≤ 1 := fun N hN => by
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_40 hN
    dsimp only [η]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hη_le : ∀ N ≥ N₀, η N ≤ η₀ := fun N hN => by
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_40 hN
    have hN_eta_le : N_eta ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hN
    have hN_gt : 1 / (2 * η₀) < (N : ℝ) := lt_of_lt_of_le hN_eta (by exact_mod_cast hN_eta_le)
    have hinv_le : (2 * (N : ℝ))⁻¹ ≤ η₀ := by
      rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ (by positivity : 0 < 2 * η₀)).mp hN_gt; linarith
    have hpow_le : η N ≤ (2 * (N : ℝ))⁻¹ := by
      dsimp only [η]
      simpa using pow_le_pow_of_le_one (show (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹ by positivity)
        (inv_le_one_of_one_le₀ (by linarith)) (show 1 ≤ 13 by omega)
    exact hpow_le.trans hinv_le
  let h2 : ℕ → WPoly s₀ c₀ R₀ 1 := fun N => hSys2 (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le
  let v2 : ℕ → WPoly s₀ c₀ R₀ 0 := fun N => v2Sys2 (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le
  let δφ2 : ℕ → ℂ → ℂ := fun N => deltaPhiSys2 (max N 40)
  let Δφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (deltaPhi (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (deltaS (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Bφ : ℕ → ℝ → ℝ → ℝ := fun N s c =>
    (Bphi (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s : ℂ) (c : ℂ)).re
  let Bs_fn : ℕ → ℝ → ℝ → ℝ := fun N s c =>
    (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s : ℂ) (c : ℂ)).re
  let Rφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (remPhi (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (δφ2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  let Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ := fun N θ x s c =>
    (remS (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (δφ2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)).re
  have hmax_eq : ∀ N ≥ N₀, max N 40 = N := fun N hN => max_eq_left (le_trans hN₀_40 hN)
  have hmaxR : ∀ N ≥ N₀, ((max N 40 : ℕ) : ℝ) = (N : ℝ) := fun N hN => by exact_mod_cast hmax_eq N hN
  have hh_bd : ∀ N ≥ N₀, (h2 N).wnorm ≤ C₁ * η N := fun N hN => by
    have h := hC₁ (max N 40) (le_max_right _ _)
    rw [hmaxR N hN] at h; exact h
  have hv_bd : ∀ N ≥ N₀, (v2 N).wnorm ≤ C_v * (η N) ^ 2 := fun N hN => by
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_40 hN
    have h1' : (v2 N).wnorm ≤ C_v * ((2 * (N : ℝ))⁻¹) ^ 30 := by
      have h := v2Sys2_wnorm_le (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le
      rw [hmaxR N hN] at h; exact h
    refine h1'.trans (mul_le_mul_of_nonneg_left ?_ hCv_nn)
    dsimp only [η]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hh0 : ∀ N, ∀ s c, (h2 N).coeff 0 0 s c = 0 := fun N s c =>
    hSys2_coeff_zero (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le 0 s c
  have hδφ_holo : ∀ N, DifferentiableOn ℂ (δφ2 N) (ball (s₀ : ℂ) (radQ R₀ 7)) := fun N =>
    deltaPhiSys2_differentiableOn (le_max_right N 40) ((radQ_le_R₀ hR₀ 7).trans hR₀_le)
  have hδφ_bd : ∀ N ≥ N₀, ∀ z ∈ ball (s₀ : ℂ) (radQ R₀ 7), ‖δφ2 N z‖ ≤ 1 * (η N) ^ 7 := fun N hN z hz => by
    rw [one_mul]; dsimp only [δφ2, η]
    have h := norm_deltaPhiSys2_le_pow7 (le_max_right N 40) ((radQ_le_R₀ hR₀ 7).trans hR₀_le) hz
    rw [hmaxR N hN] at h; exact h
  have hAs2_eq : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As 2).coeff 0 0 s' c' = A2s_2 N s' c' := by
    intro N hN s' hs' c' hc'
    have h2ex := avgStage_two_As_exact (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)
      (fun n s'' c'' => hSys2_coeff_zero (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le n s'' c'') hs' hc'
    rw [h2ex]
    have hw := hSys2_wronskian_sum (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le
      (show radQ R₀ 1 < R₀ from by unfold radQ; linarith)
      (ball_subset_ball (radQ_anti hR₀ (show 1 ≤ 6 by omega)) hs') (c := c')
    dsimp only [h2, v2] at hw ⊢
    rw [hw]
    unfold v2Sys2 WPoly.ofHolo0 A2s_2
    simp only [and_self, ↓reduceIte]
    rw [hmax_eq N hN]; ring
  have hA2s_bd : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ‖A2s_2 N s' c'‖ ≤ ((M_F + 1) / (2 * Real.pi)) * muN N := by
    intro N hN s' hs' c' hc'
    have hNa2 : N_a2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hmu_pos : 0 < muN N := by have : 40 ≤ N := le_trans hN₀_40 hN; dsimp only [muN]; positivity
    have h1' := hN_a2 N hNa2 (s', c') ⟨ball_subset_closedBall hs', hc'⟩
    simp only [iteratedDeriv_zero] at h1'
    rw [dist_comm, dist_eq_norm] at h1'
    have htri := norm_add_le (2 * (Real.pi : ℂ) * A2s_2 N s' c' / (muN N : ℂ) - F_cotC c' s') (F_cotC c' s')
    simp only [sub_add_cancel] at htri
    have hbd_sc : ‖2 * (Real.pi : ℂ) * A2s_2 N s' c' / (muN N : ℂ)‖ ≤ M_F + 1 := by
      linarith [hFcot_bd s' hs' c' hc']
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos,
      div_le_iff₀ hmu_pos] at hbd_sc
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pi_pos]; linarith
  have hBs_tail_bd : ∀ N ≥ N₀, ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      ‖Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' - A2s_2 N s' c'‖ ≤ 4 * C6 * (η N) ^ 3 := by
    intro N hN s' hs' c' hc'
    rw [← hAs2_eq N hN s' hs' c' hc']
    have hC6 := hC6_all (max N 40) (h2 N) (v2 N) (hη_pos N hN).le (hh_bd N hN) (hv_bd N hN)
    have h1_ex := avgStage_one_exact (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (hh0 N)
    have hmono1 := avgStage_coeff_mono (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (show 1 ≤ 6 by omega) (by omega) 1 le_rfl
    have hA1s_0 : ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As 1).coeff 0 0 s' c' = 0 := by
      rw [congrFun (congrFun (congrFun (congrFun hmono1.2.2.2 0) 0) s') c']; exact h1_ex.1 0 0 s' c'
    unfold Bs
    have hIcc : Finset.Icc 1 6 = insert 1 (insert 2 (Finset.Icc 3 6)) := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), hA1s_0, zero_add, add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.Icc 3 6, ‖((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As q).coeff 0 0 s' c'‖
        ≤ ∑ _q ∈ Finset.Icc 3 6, (C6 * (η N) ^ 3) := Finset.sum_le_sum fun q hq => by
          have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hq).1
          have hev := WPoly.norm_eval_le ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As q) le_rfl 0 (φ := 0) (by simp) hs' hc'
          rw [(avgStage_A_eval_eq_coeff00 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) 6 (by omega) q _ _ _ _).2] at hev
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
          exact hev.trans ((hC6 q).2.2.2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (hη_pos N hN).le (hη_le1 N hN) hq3) (by linarith)))
      _ = 4 * C6 * (η N) ^ 3 := by rw [Finset.sum_const, show (Finset.Icc 3 6).card = 4 by decide, nsmul_eq_mul]; ring
  have hη3_le_mu : ∀ N ≥ N₀, (η N) ^ 3 ≤ muN N := fun N hN => by
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀_40 hN
    dsimp only [η, muN]; rw [← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have hδ_lt_half : δ < radQ R₀ 8 / 2 := by
    have := radQ_pos hR₀ (show 8 ≤ 11 by omega); dsimp only [δ]; linarith
  have hUs_sub_half : U_s ⊆ Ioo (s₀ - radQ R₀ 8 / 2) (s₀ + radQ R₀ 8 / 2) := fun s hs => by
    have h1 : s₀ - δ < s := hs.1; have h2 : s < s₀ + δ := hs.2
    dsimp only [δ, radQ, R₀] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hUc_sub_half : U_c ⊆ Ioo (c₀ - radQ R₀ 8 / 2) (c₀ + radQ R₀ 8 / 2) := fun c hc => by
    have h1 : c₀ - δ < c := hc.1; have h2 : c < c₀ + δ := hc.2
    dsimp only [δ, radQ, R₀] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hUs_ball : ∀ s ∈ U_s, (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) := fun s hs => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 : s₀ - δ < s := hs.1; have h2 : s < s₀ + δ := hs.2
    dsimp only [s₀, δ, radQ, R₀] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  have hUc_ball : ∀ c ∈ U_c, (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := fun c hc => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h1 : c₀ - δ < c := hc.1; have h2 : c < c₀ + δ := hc.2
    dsimp only [δ, radQ, R₀] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨N₀, hN₀_40, Δφ, Δs, Bφ, Bs_fn, Rφ, Rs, ?_, ?_, ?_, ?_⟩
  · -- (1) Joint C^∞ smoothness and 2π-periodicity
    intro N hN
    have hremN := hrem_all (max N 40) (h2 N) (v2 N) (δφ2 N) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hh_bd N hN) (hv_bd N hN) (hδφ_bd N hN)
    have hjoint := joint_contDiffOn_avg_objects (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (δφ2 N) (hδφ_holo N)
      (fun θ x s c hs hc => (hremN θ (φ := (x : ℂ)) (by simp) hs hc).2.2.1)
      (fun θ x s c hs hc => by
        have hlb := (hremN θ (φ := (x : ℂ)) (by simp) hs hc).2.2.2.1
        intro h0; rw [h0, norm_zero] at hlb; linarith)
    have hDom4_sub : {p : EuclideanSpace ℝ (Fin 4) | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c} ⊆
        {p : EuclideanSpace ℝ (Fin 4) | p.ofLp 2 ∈ Ioo (s₀ - radQ R₀ 8) (s₀ + radQ R₀ 8) ∧
          p.ofLp 3 ∈ Ioo (c₀ - radQ R₀ 8) (c₀ + radQ R₀ 8)} := fun p hp => by
      have h1 : s₀ - δ < p.ofLp 2 := hp.1.1; have h2' : p.ofLp 2 < s₀ + δ := hp.1.2
      have h3 : c₀ - δ < p.ofLp 3 := hp.2.1; have h4 : p.ofLp 3 < c₀ + δ := hp.2.2
      have := radQ_pos hR₀ (show 8 ≤ 11 by omega)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hdiff2 := differentiableOn_Bphi_Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)
    have hC6 := hC6_all (max N 40) (h2 N) (v2 N) (hη_pos N hN).le (hh_bd N hN) (hv_bd N hN)
    have hB_bd : ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bphi (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c‖ ≤ 6 * C6 ∧
        ‖Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c‖ ≤ 6 * C6 := fun s hs c hc => by
      constructor
      · unfold Bphi; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).Aφ q) le_rfl 0 (φ := 0) (by simp) hs hc
              rw [(avgStage_A_eval_eq_coeff00 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) 6 (by omega) q _ _ _ _).1] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.1.trans (by
                have := pow_le_one₀ (hη_pos N hN).le (hη_le1 N hN) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
      · unfold Bs; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As q) le_rfl 0 (φ := 0) (by simp) hs hc
              rw [(avgStage_A_eval_eq_coeff00 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) 6 (by omega) q _ _ _ _).2] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.2.trans (by
                have := pow_le_one₀ (hη_pos N hN).le (hη_le1 N hN) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
    have hDom2_sub : {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c} ⊆
        {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ Ioo (s₀ - radQ R₀ 6 / 2) (s₀ + radQ R₀ 6 / 2) ∧
          p.ofLp 1 ∈ Ioo (c₀ - radQ R₀ 6 / 2) (c₀ + radQ R₀ 6 / 2)} := fun p hp => by
      have h1 : s₀ - δ < p.ofLp 0 := hp.1.1; have h2' : p.ofLp 0 < s₀ + δ := hp.1.2
      have h3 : c₀ - δ < p.ofLp 1 := hp.2.1; have h4 : p.ofLp 1 < c₀ + δ := hp.2.2
      dsimp only [s₀, δ, radQ, R₀] at h1 h2' h3 h4 ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hcd_Bφ := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).1) (fun s hs => (hdiff2.2 s hs).1)
      (fun s hs c hc => (hB_bd s hs c hc).1)).1.mono hDom2_sub
    have hcd_Bs := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by positivity)
      (fun c hc => (hdiff2.1 c hc).2) (fun s hs => (hdiff2.2 s hs).2)
      (fun s hs c hc => (hB_bd s hs c hc).2)).1.mono hDom2_sub
    refine ⟨hjoint.1.mono hDom4_sub, hjoint.2.1.mono hDom4_sub, hjoint.2.2.1.mono hDom4_sub,
      hjoint.2.2.2.mono hDom4_sub, hcd_Bφ, hcd_Bs, ?_, ?_, ?_, ?_⟩
    · intro θ x s c; dsimp only [Δφ]
      have hper := deltaPhi_periodic (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2]⟩
    · intro θ x s c; dsimp only [Δs]
      have hper := deltaS_periodic (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2]⟩
    · intro θ x s c; dsimp only [Rφ]
      have hper := remPhi_remS_periodic (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (δφ2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.1], by push_cast; rw [hper.2.1]⟩
    · intro θ x s c; dsimp only [Rs]
      have hper := remPhi_remS_periodic (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (δφ2 N) (θ : ℂ) (x : ℂ) (s : ℂ) (c : ℂ)
      exact ⟨by push_cast; rw [hper.2.2.1], by push_cast; rw [hper.2.2.2]⟩
  · -- (2) Uniform-in-(N, θ, x) C^k bounds
    intro k
    obtain ⟨C_B, _, C_Δk, C_Rk, hCB, _, hCΔk, hCRk, hck⟩ := hCK_all k
    let C_Bs_k : ℝ := (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * ((M_F + 1) / (2 * Real.pi) + 4 * C6) / (radQ R₀ 6 / 2) ^ k
    refine ⟨max (max (max C_B C_Bs_k) C_Δk) C_Rk, by positivity, fun N hN => ?_⟩
    have hckN := hck (max N 40) (h2 N) (v2 N) (δφ2 N) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_right _ _))) (hη_le1 N hN)
      (hh0 N) (hh_bd N hN) (hv_bd N hN) (hδφ_holo N) (hδφ_bd N hN)
    have hdiff2 := differentiableOn_Bphi_Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)
    have hBs_mu_bd : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c'‖ ≤ ((M_F + 1) / (2 * Real.pi) + 4 * C6) * muN N :=
      fun s' hs' c' hc' => by
      have htri := norm_add_le (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' - A2s_2 N s' c') (A2s_2 N s' c')
      simp only [sub_add_cancel] at htri
      have ht := (hBs_tail_bd N hN s' hs' c' hc').trans (mul_le_mul_of_nonneg_left (hη3_le_mu N hN) (by positivity))
      linarith [hA2s_bd N hN s' hs' c' hc']
    have h2_Bs := (holo_polydisc2_real_contDiffOn_and_iteratedFDeriv_le hr6_pos hr6_pos (by
      have : 0 ≤ muN N := by dsimp only [muN]; positivity
      positivity) (fun c hc => (hdiff2.1 c hc).2) (fun s hs => (hdiff2.2 s hs).2) hBs_mu_bd).2 k
    constructor
    · intro p hp0 hp1
      have hp_in6 : p.ofLp 0 ∈ Ioo (s₀ - radQ R₀ 6 / 2) (s₀ + radQ R₀ 6 / 2) ∧
          p.ofLp 1 ∈ Ioo (c₀ - radQ R₀ 6 / 2) (c₀ + radQ R₀ 6 / 2) := by
        have h1 : s₀ - δ < p.ofLp 0 := hp0.1; have h2' : p.ofLp 0 < s₀ + δ := hp0.2
        have h3 : c₀ - δ < p.ofLp 1 := hp1.1; have h4 : p.ofLp 1 < c₀ + δ := hp1.2
        dsimp only [δ, radQ, R₀] at h1 h2' h3 h4 ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hBφ_k := (hckN.1 p (hUs_sub_half hp0) (hUc_sub_half hp1)).1
      have hBs_k : ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs_fn N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_Bs_k * muN N :=
        (h2_Bs p hp_in6).trans_eq (by dsimp only [C_Bs_k]; rw [min_self]; ring)
      exact ⟨hBφ_k.trans (mul_le_mul_of_nonneg_right
              (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (by positivity)),
             hBs_k.trans (mul_le_mul_of_nonneg_right
              (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)) (by dsimp only [muN]; positivity))⟩
    · intro θ p hp1 hp2
      have h3 := hckN.2 θ p (hUs_sub_half hp1) (hUc_sub_half hp2)
      exact ⟨h3.1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),
             h3.2.1.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)),
             h3.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
             h3.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · -- (3) C^{k, l} uniform convergence of 2π * Bs / μ_N → F_cot on U_s ×ˢ U_c
    intro k l
    let K_s : Set ℂ := Complex.ofReal '' Icc (s₀ - δ) (s₀ + δ)
    have hK_comp : IsCompact K_s := isCompact_Icc.image Complex.continuous_ofReal
    have hK_sub : K_s ⊆ ball (s₀ : ℂ) (1 / 168) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : s₀ - δ ≤ s := hs.1; have h2' : s ≤ s₀ + δ := hs.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hsys2 := sys2_drift_tendsto c₀ (R_c := radQ R₀ 8) hK_sub hK_comp k l
    let C_tail : ℝ := (l.factorial : ℝ) * (k.factorial : ℝ) * (2 * Real.pi * (4 * C6)) /
      ((radQ R₀ 6 / 2) ^ l * (radQ R₀ 6 / 2) ^ k)
    have hCtail_nn : 0 ≤ C_tail := by dsimp only [C_tail]; positivity
    rw [Metric.tendstoUniformlyOn_iff] at hsys2 ⊢
    intro ε hε
    obtain ⟨N_tail, hN_tail⟩ := exists_nat_gt (C_tail / (ε / 2))
    filter_upwards [hsys2 (ε / 2) (half_pos hε), Filter.eventually_ge_atTop (max N₀ (max N_tail 1))] with N h1_unif hN p hp
    have hN_N0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hN40 : 40 ≤ N := le_trans hN₀_40 hN_N0
    have hN_sng : N_sng_d ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_N0
    have hN_gt : C_tail / (ε / 2) < (N : ℝ) :=
      lt_of_lt_of_le hN_tail (by exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    rcases hp with ⟨hps, hpc⟩
    have hp1_K : (p.1 : ℂ) ∈ K_s := ⟨p.1, ⟨hps.1.le, hps.2.le⟩, rfl⟩
    have hp2_ball : (p.2 : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := hUc_ball p.2 hpc
    have hdist1 : ‖iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cotC c s) (p.1 : ℂ)) (p.2 : ℂ)‖ < ε / 2 := by
      have h := h1_unif ((p.1 : ℂ), (p.2 : ℂ)) ⟨hp1_K, hp2_ball⟩
      rwa [dist_comm, dist_eq_norm] at h
    have hBs_holo := differentiableOn_Bphi_Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)
    have hC6 := hC6_all (max N 40) (h2 N) (v2 N) (hη_pos N hN_N0).le (hh_bd N hN_N0) (hv_bd N hN_N0)
    have hmu_pos : 0 < muN N := by dsimp only [muN]; positivity
    have hBs_real_eq : ∀ s' c' : ℝ, (s' : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6) → (c' : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6) →
        (2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ)).im = 0 := by
      intro s' c' hs' hc'
      have him : (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ)).im = 0 := by
        unfold Bs; rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun q _ => ?_
        rw [← (avgStage_A_eval_eq_coeff00 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) 6 (by omega) q 0 0 (s' : ℂ) (c' : ℂ)).2]
        exact WPoly.eval_im_eq_zero _ 0 0 s' c' hs' hc'
      have h1' : (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ)) =
          ((Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ)).re : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [h1']
      have h2' : 2 * (Real.pi : ℂ) * ((Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ)).re : ℂ) / (muN N : ℂ) =
          (((2 * Real.pi * (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ)).re / muN N) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h2', Complex.ofReal_im]
    have hBs_re_simp : ∀ s' c' : ℝ,
        2 * Real.pi * Bs_fn N s' c' / muN N =
        (2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ)).re := by
      intro s' c'; dsimp only [Bs_fn]
      have h1' : (2 * (Real.pi : ℂ) / (muN N : ℂ)) = (((2 * Real.pi / muN N : ℝ) : ℂ)) := by push_cast; rfl
      rw [show 2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ) / (muN N : ℂ) =
        (((2 * Real.pi / muN N : ℝ) : ℂ)) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (s' : ℂ) (c' : ℂ) by
          rw [← h1']; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hBs_bd6 : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
        ‖2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' / (muN N : ℂ)‖ ≤
        2 * Real.pi * (6 * C6) / muN N := fun s' hs' c' hc' => by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
      have hsum6 : ‖Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c'‖ ≤ 6 * C6 := by
        unfold Bs; refine (norm_sum_le _ _).trans ?_
        calc ∑ q ∈ Finset.Icc 1 6, _ ≤ ∑ _q ∈ Finset.Icc 1 6, C6 := Finset.sum_le_sum fun q _ => by
              have hev := WPoly.norm_eval_le ((D6 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N)).As q) le_rfl 0 (φ := 0) (by simp) hs' hc'
              rw [(avgStage_A_eval_eq_coeff00 (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) 6 (by omega) q _ _ _ _).2] at hev
              simp only [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at hev
              exact hev.trans ((hC6 q).2.2.2.trans (by
                have := pow_le_one₀ (hη_pos N hN_N0).le (hη_le1 N hN_N0) (n := q); nlinarith))
          _ = 6 * C6 := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum6 (by positivity)) hmu_pos.le
    have hp1_ball6 : (p.1 : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6 / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : s₀ - δ < p.1 := hps.1; have h2' : p.1 < s₀ + δ := hps.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hp2_ball6 : (p.2 : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6 / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      have h1 : c₀ - δ < p.2 := hpc.1; have h2' : p.2 < c₀ + δ := hpc.2
      dsimp only [δ, radQ, R₀] at h1 h2' ⊢
      exact ⟨by linarith, by linarith⟩
    have hBs_real_deriv : iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs_fn N s c / muN N) p.1) p.2 =
        (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ)).re := by
      simp_rw [hBs_re_simp]
      exact real_mixed_iteratedDeriv_eq_re (by positivity)
        (fun c' hc' => ((differentiableOn_const _).mul (hBs_holo.1 c' hc').2).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hBs_holo.2 s' hs').2).div_const _)
        hBs_bd6 hBs_real_eq k l (ball_subset_ball (half_lt_self hr6_pos).le hp1_ball6)
        (ball_subset_ball (half_lt_self hr6_pos).le hp2_ball6)
    have hF_real_deriv : iteratedDeriv l (fun c => iteratedDeriv k (fun s => SeriesLimits6a.F_cot c s) p.1) p.2 =
        (iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cotC c s) (p.1 : ℂ)) (p.2 : ℂ)).re := by
      have hre : ∀ s' c' : ℝ, SeriesLimits6a.F_cot c' s' = (F_cotC (c' : ℂ) (s' : ℂ)).re := fun s' c' => by
        rw [F_cotC_ofReal, Complex.ofReal_re]
      simp_rw [hre]
      exact real_mixed_iteratedDeriv_eq_re hMF_nn
        (fun c' _ => hFcot_holo_s c')
        (fun s' _ => (differentiableOn_const _).mul (differentiableOn_id.neg.add (differentiableOn_const _)))
        hFcot_bd (fun s' c' _ _ => by rw [F_cotC_ofReal, Complex.ofReal_im])
        k l (ball_subset_ball (half_lt_self hr6_pos).le hp1_ball6)
        (ball_subset_ball (half_lt_self hr6_pos).le hp2_ball6)
    have hA2s_holo_s : ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6), DifferentiableOn ℂ (fun s' => A2s_2 N s' c') (ball (s₀ : ℂ) (radQ R₀ 6)) := by
      intro c' _
      unfold A2s_2
      have hr_d := differentiableOn_rC (by omega : 1 ≤ N) hs₀ ((radQ_le_R₀ hR₀ 6).trans hR₀_le)
      have hM_d := differentiableOn_M2C (by omega : 1 ≤ N) ((radQ_le_R₀ hR₀ 6).trans hR₀_le)
      exact (((differentiableOn_const c').mul hM_d).mul (hr_d.pow 30)).neg.add
        ((((differentiableOn_const _).mul (hM_d.pow 2)).mul (hr_d.pow 30)).mul (hN_sng_d N hN_sng))
    have hA2s_holo_c : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), DifferentiableOn ℂ (fun c' => A2s_2 N s' c') (ball (c₀ : ℂ) (radQ R₀ 6)) := by
      intro s' _; unfold A2s_2
      exact ((differentiableOn_id.mul (differentiableOn_const _)).mul (differentiableOn_const _)).neg.add (differentiableOn_const _)
    have hdiff_tail : ‖iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
        iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ)‖ < ε / 2 := by
      have hsub_bd : ∀ s' ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c' ∈ ball (c₀ : ℂ) (radQ R₀ 6),
          ‖2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' / (muN N : ℂ) -
            2 * (Real.pi : ℂ) * A2s_2 N s' c' / (muN N : ℂ)‖ ≤
            2 * Real.pi * (4 * C6) / (N : ℝ) := fun s' hs' c' hc' => by
        have hrew : 2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' / (muN N : ℂ) -
            2 * (Real.pi : ℂ) * A2s_2 N s' c' / (muN N : ℂ) =
            (2 * (Real.pi : ℂ) / (muN N : ℂ)) * (Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' - A2s_2 N s' c') := by ring
        rw [hrew, norm_mul, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
        have hratio : (η N) ^ 3 / muN N ≤ 1 / (N : ℝ) := by
          have hN40' : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN40
          have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have h39 : (η N) ^ 3 / muN N = ((2 * (N : ℝ))⁻¹) ^ 9 := by
            dsimp only [η, muN]; rw [← pow_mul]
            have hne : ((2 * (N : ℝ))⁻¹) ^ 30 ≠ 0 := by positivity
            rw [show (13 * 3 : ℕ) = 30 + 9 by norm_num, pow_add, mul_div_cancel_left₀ _ hne]
          rw [h39]
          have h1' : ((2 * (N : ℝ))⁻¹) ^ 9 ≤ (2 * (N : ℝ))⁻¹ := by
            simpa using pow_le_pow_of_le_one (by positivity) hρ_le1 (show 1 ≤ 9 by omega)
          have h2' : (2 * (N : ℝ))⁻¹ ≤ 1 / (N : ℝ) := by
            rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
          exact h1'.trans h2'
        calc (2 * Real.pi / muN N) * ‖Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s' c' - A2s_2 N s' c'‖
            ≤ (2 * Real.pi / muN N) * (4 * C6 * (η N) ^ 3) :=
              mul_le_mul_of_nonneg_left (hBs_tail_bd N hN_N0 s' hs' c' hc') (by positivity)
          _ = 2 * Real.pi * (4 * C6) * ((η N) ^ 3 / muN N) := by ring
          _ ≤ 2 * Real.pi * (4 * C6) * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hratio (by positivity)
          _ = 2 * Real.pi * (4 * C6) / (N : ℝ) := by ring
      have hpd := norm_mixed_iteratedDeriv_sub_le hr6_pos (by positivity)
        (fun c' hc' => ((differentiableOn_const _).mul (hBs_holo.1 c' hc').2).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hBs_holo.2 s' hs').2).div_const _)
        (fun c' hc' => ((differentiableOn_const _).mul (hA2s_holo_s c' hc')).div_const _)
        (fun s' hs' => ((differentiableOn_const _).mul (hA2s_holo_c s' hs')).div_const _)
        ⟨2 * Real.pi * (6 * C6) / muN N, by positivity, hBs_bd6⟩
        ⟨M_F + 1, by positivity, fun s' hs' c' hc' => by
          change ‖2 * (Real.pi : ℂ) * A2s_2 N s' c' / (muN N : ℂ)‖ ≤ M_F + 1
          rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_pos hmu_pos]
          have := hA2s_bd N hN_N0 s' hs' c' hc'
          calc 2 * Real.pi * ‖A2s_2 N s' c'‖ / muN N
              ≤ 2 * Real.pi * (((M_F + 1) / (2 * Real.pi)) * muN N) / muN N := by gcongr
            _ = M_F + 1 := by field_simp [ne_of_gt Real.pi_pos, ne_of_gt hmu_pos]⟩
        hsub_bd k l hp1_ball6 hp2_ball6
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      calc _ ≤ (l.factorial : ℝ) * (k.factorial : ℝ) * (2 * Real.pi * (4 * C6) / (N : ℝ)) /
              ((radQ R₀ 6 / 2) ^ l * (radQ R₀ 6 / 2) ^ k) := hpd
        _ = C_tail / (N : ℝ) := by dsimp only [C_tail]; ring
        _ < ε / 2 := (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ (half_pos hε)).mp hN_gt |>.trans_eq (mul_comm _ _))
    rw [dist_comm, dist_eq_norm, hBs_real_deriv, hF_real_deriv, Real.norm_eq_abs, ← Complex.sub_re]
    have hre_le := Complex.abs_re_le_norm
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ) -
       iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cotC c s) (p.1 : ℂ)) (p.2 : ℂ))
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * Bs (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ))
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
        2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) (p.1 : ℂ)) (p.2 : ℂ))
      (iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cotC c s) (p.1 : ℂ)) (p.2 : ℂ))
    linarith
  · -- (4) Exact pushforward to CollarGeometry.collarDrift2
    intro N hN c hc x s θ hs hx_ode hs_ode
    have hremN := hrem_all (max N 40) (h2 N) (v2 N) (δφ2 N) (hη_pos N hN)
      ((hη_le N hN).trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hh_bd N hN) (hv_bd N hN) (hδφ_bd N hN)
    have hhs : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8) := hUs_ball (s θ) hs
    have hhc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8) := hUc_ball c hc
    have hr := hremN θ (φ := (x θ : ℂ)) (by simp) hhs hhc
    have hdet_ne : detDW (max N 40) hs₀ hR₀ hR₀_le (h2 N) (v2 N) (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ≠ 0 := by
      intro h0; have := hr.2.2.2.1; rw [h0, norm_zero] at this; linarith
    have hmax := hmaxR N hN
    have hres := sys2_real_collar_ode (max N 40) (le_max_right _ _) c₀ hR₀ hR₀_le c hhc hhs hr.2.2.1 hdet_ne
      (by simpa [Bφ, Rφ, hmax] using hx_ode) (by simpa [Bs_fn, Rs] using hs_ode)
    simpa [Δφ, Δs, hmax] using hres

end AttractingTori.Proofs.AveragingBridge
