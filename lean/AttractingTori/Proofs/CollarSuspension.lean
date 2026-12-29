-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.FlowTransfer
public import AttractingTori.Proofs.GraphTransform
public import AttractingTori.Proofs.CircleKAM2
public import AttractingTori.Proofs.CollarGeometry
public import AttractingTori.Proofs.SuspensionCore
public import AttractingTori.Proofs.Poly3D
public import AttractingTori.Proofs.HopfPoly
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.CollarSuspension

open scoped Real ContDiff Topology BigOperators RealInnerProductSpace
open Set Metric Filter AttractingTori
open AttractingTori.Proofs.ODEFlows AttractingTori.Proofs.FlowTransfer
open AttractingTori.Proofs.CircleKAM AttractingTori.Proofs.CircleKAM2
open AttractingTori.Proofs.CollarGeometry AttractingTori.Proofs.SuspensionCore
open AttractingTori.Proofs.Poly3D AttractingTori.Proofs.HopfPoly AttractingTori.Proofs.SeriesLimits

/-!
# Generic Collar Suspension for System 1 (`ℝ³`) and System 2 (`S³`)

This file bridges the averaged `θ`-time ODE + return-map invariant graph + Diophantine circle
conjugacy (from `GraphTransform`, `CircleKAM2`, and `AveragingReturn`/`ReturnODE`) to all
geometric and dynamical conclusions in ambient coordinates (`ℝ³` for `polyField3D c`, `S³` for
`hopfPolyField c`):

1. `CollarChart n M`: abstract smooth collar chart with concrete instantiations
   `collarChart1 c : CollarChart 3 Set.univ` and `collarChart2 c : CollarChart 4 (unitSphere 4)`.
2. `SuspensionData chart`: packages the averaged `θ`-time ODE `(V_x, V_s)`, its flow `(x_sol, s_sol)`,
   the averaging coordinate change `(Δφ, Δs)`, the `C^∞` `1`-periodic invariant graph `h`, and the
   `C^∞` Diophantine circle conjugacy `H`.
3. `collarGraphR D` and `collarTorus D : EmbeddedTorus ∞ 2 n M`: exact `C^∞` `(2π, 2π)`-periodic
   radial graph parametrization of the suspended torus.
4. `collarTorus_smoothlyConjToDiophantineFlow` & `collarTorus_isInvariantSet`: exact smooth
   Diophantine flow conjugacy via `SuspensionCore.smoothlyConjToDiophantineFlow_of_return_conj`.
5. `collarTorus_isLocallyMaximal_of_fwd` & `collarTorus_isLocallyMaximal_of_bwd`: local maximality
   from forward or backward strip contraction.
6. `collarTorus_isAbsJNormallyAttracting_all_of_fwd` &
   `collarTorus_isAbsJNormallyAttracting_neg_all_of_bwd`: absolute `j`-normal attraction (resp.
   repulsion) for all `j ≥ 1` via the ambient signed radial coordinate `ρ_rad = r_inv - R(θ_inv, φ_inv)`.
-/

/-! ### 1. Elementary `C^∞` `arg` charts, `mobiusTheta`, and `2 × 2` linear algebra -/

private lemma periodic_int_add_two_pi {f : ℝ → ℝ}
    (hper : ∀ x : ℝ, f (x + 2 * Real.pi) = f x) (x : ℝ) (k : ℤ) :
    f (x + 2 * Real.pi * (k : ℝ)) = f x := by
  have hsub : ∀ y : ℝ, f (y - 2 * Real.pi) = f y := fun y => by
    have := hper (y - 2 * Real.pi); rw [sub_add_cancel] at this; exact this.symm
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      have h : x + 2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) =
          (x + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
      rw [h, hper, ih]
  · induction n with
    | zero => simp
    | succ n ih =>
      have h : x + 2 * Real.pi * ((-(n + 1 : ℕ) : ℤ) : ℝ) =
          (x + 2 * Real.pi * ((-(n : ℕ) : ℤ) : ℝ)) - 2 * Real.pi := by push_cast; ring
      rw [h, hsub, ih]

private lemma periodic_int_prod_add_two_pi {F : ℝ × ℝ → ℝ}
    (hper : ∀ θ φ, F (θ + 2 * Real.pi, φ) = F (θ, φ) ∧ F (θ, φ + 2 * Real.pi) = F (θ, φ))
    (θ φ : ℝ) (k₁ k₂ : ℤ) :
    F (θ + 2 * Real.pi * (k₁ : ℝ), φ + 2 * Real.pi * (k₂ : ℝ)) = F (θ, φ) := by
  have h1 := periodic_int_add_two_pi (f := fun a => F (a, φ + 2 * Real.pi * (k₂ : ℝ)))
    (fun a => (hper a _).1) θ k₁
  have h2 := periodic_int_add_two_pi (f := fun b => F (θ, b))
    (fun b => (hper θ b).2) φ k₂
  exact h1.trans h2

/-- Local `C^∞` lift of `Complex.arg` around any nonzero `z₀ ∈ ℂ` via the four `arctan` charts. -/
private lemma exists_contDiffAt_arg_lift {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ g : ℂ → ℝ, ContDiffAt ℝ ∞ g z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ∃ k : ℤ, Complex.arg z = g z + 2 * Real.pi * (k : ℝ) := by
  have hre_cd : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him_cd : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hcase : 0 < z₀.re ∨ z₀.re < 0 ∨ 0 < z₀.im ∨ z₀.im < 0 := by
    by_contra h
    push Not at h
    apply hz₀
    exact Complex.ext (by simp only [Complex.zero_re]; linarith) (by simp only [Complex.zero_im]; linarith)
  have hnorm_sq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rcases hcase with hre_pos | hre_neg | him_pos | him_neg
  · -- Case 1: z₀.re > 0, g(z) = arctan (z.im / z.re)
    refine ⟨fun z => Real.arctan (z.im / z.re), ?_, ?_⟩
    · exact Real.contDiff_arctan.contDiffAt.comp z₀
        (him_cd.contDiffAt.div hre_cd.contDiffAt hre_pos.ne')
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos] with z hz
      have hzne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; linarith
      have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / z.re := by
        have h1 : 1 + (z.im / z.re) ^ 2 = ‖z‖ ^ 2 / z.re ^ 2 := by
          field_simp [hz.ne']; linarith [hnorm_sq z]
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hz.le]
      have hcos : Real.cos (Complex.arg z) = Real.cos (Real.arctan (z.im / z.re)) := by
        rw [Complex.cos_arg hzne, Real.cos_arctan, hsq]
        field_simp [hz.ne', (norm_pos_iff.mpr hzne).ne']
      have hsin : Real.sin (Complex.arg z) = Real.sin (Real.arctan (z.im / z.re)) := by
        rw [Complex.sin_arg, Real.sin_arctan, hsq]
        field_simp [hz.ne', (norm_pos_iff.mpr hzne).ne']
      exact eq_add_int_mul_two_pi_of_cos_sin_eq hcos hsin
  · -- Case 2: z₀.re < 0, g(z) = arctan (z.im / z.re) + π
    refine ⟨fun z => Real.arctan (z.im / z.re) + Real.pi, ?_, ?_⟩
    · exact (Real.contDiff_arctan.contDiffAt.comp z₀
        (him_cd.contDiffAt.div hre_cd.contDiffAt hre_neg.ne)).add contDiffAt_const
    · filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hre_neg] with z hz
      have hzne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hz; linarith
      have hsq : Real.sqrt (1 + (z.im / z.re) ^ 2) = ‖z‖ / (-z.re) := by
        have h1 : 1 + (z.im / z.re) ^ 2 = ‖z‖ ^ 2 / (-z.re) ^ 2 := by
          field_simp [hz.ne]; linarith [hnorm_sq z]
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg z),
          Real.sqrt_sq (by linarith : 0 ≤ -z.re)]
      have hcos : Real.cos (Complex.arg z) = Real.cos (Real.arctan (z.im / z.re) + Real.pi) := by
        rw [Complex.cos_arg hzne, Real.cos_add_pi, Real.cos_arctan, hsq]
        field_simp [hz.ne, (norm_pos_iff.mpr hzne).ne']
      have hsin : Real.sin (Complex.arg z) = Real.sin (Real.arctan (z.im / z.re) + Real.pi) := by
        rw [Complex.sin_arg, Real.sin_add_pi, Real.sin_arctan, hsq]
        field_simp [hz.ne, (norm_pos_iff.mpr hzne).ne']
      exact eq_add_int_mul_two_pi_of_cos_sin_eq hcos hsin
  · -- Case 3: z₀.im > 0, g(z) = π / 2 - arctan (z.re / z.im)
    refine ⟨fun z => Real.pi / 2 - Real.arctan (z.re / z.im), ?_, ?_⟩
    · exact contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
        (hre_cd.contDiffAt.div him_cd.contDiffAt him_pos.ne'))
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds him_pos] with z hz
      have hzne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; linarith
      have hsq : Real.sqrt (1 + (z.re / z.im) ^ 2) = ‖z‖ / z.im := by
        have h1 : 1 + (z.re / z.im) ^ 2 = ‖z‖ ^ 2 / z.im ^ 2 := by
          field_simp [hz.ne']; linarith [hnorm_sq z]
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hz.le]
      have hcos : Real.cos (Complex.arg z) = Real.cos (Real.pi / 2 - Real.arctan (z.re / z.im)) := by
        rw [Complex.cos_arg hzne, Real.cos_pi_div_two_sub, Real.sin_arctan, hsq]
        field_simp [hz.ne', (norm_pos_iff.mpr hzne).ne']
      have hsin : Real.sin (Complex.arg z) = Real.sin (Real.pi / 2 - Real.arctan (z.re / z.im)) := by
        rw [Complex.sin_arg, Real.sin_pi_div_two_sub, Real.cos_arctan, hsq]
        field_simp [hz.ne', (norm_pos_iff.mpr hzne).ne']
      exact eq_add_int_mul_two_pi_of_cos_sin_eq hcos hsin
  · -- Case 4: z₀.im < 0, g(z) = -(π / 2) - arctan (z.re / z.im)
    refine ⟨fun z => -(Real.pi / 2) - Real.arctan (z.re / z.im), ?_, ?_⟩
    · exact contDiffAt_const.sub (Real.contDiff_arctan.contDiffAt.comp z₀
        (hre_cd.contDiffAt.div him_cd.contDiffAt him_neg.ne))
    · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds him_neg] with z hz
      have hzne : z ≠ 0 := fun h0 => by rw [h0, Complex.zero_im] at hz; linarith
      have hsq : Real.sqrt (1 + (z.re / z.im) ^ 2) = ‖z‖ / (-z.im) := by
        have h1 : 1 + (z.re / z.im) ^ 2 = ‖z‖ ^ 2 / (-z.im) ^ 2 := by
          field_simp [hz.ne]; linarith [hnorm_sq z]
        rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg z),
          Real.sqrt_sq (by linarith : 0 ≤ -z.im)]
      have hcos : Real.cos (Complex.arg z) = Real.cos (-(Real.pi / 2) - Real.arctan (z.re / z.im)) := by
        rw [Complex.cos_arg hzne, show -(Real.pi / 2) - Real.arctan (z.re / z.im) =
          -(Real.pi / 2 + Real.arctan (z.re / z.im)) by ring, Real.cos_neg,
          Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sin_arctan, hsq]
        field_simp [hz.ne, (norm_pos_iff.mpr hzne).ne']; ring
      have hsin : Real.sin (Complex.arg z) = Real.sin (-(Real.pi / 2) - Real.arctan (z.re / z.im)) := by
        rw [Complex.sin_arg, show -(Real.pi / 2) - Real.arctan (z.re / z.im) =
          -(Real.pi / 2 + Real.arctan (z.re / z.im)) by ring, Real.sin_neg,
          Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_arctan, hsq]
        field_simp [hz.ne, (norm_pos_iff.mpr hzne).ne']; ring
      exact eq_add_int_mul_two_pi_of_cos_sin_eq hcos hsin

/-- `C^∞` regularity of `(z₁, z₂) ↦ F (Complex.arg z₁, Complex.arg z₂)` at `(z₁₀, z₂₀)` with
`z₁₀ ≠ 0` and `z₂₀ ≠ 0` for any `C^∞` `(2π, 2π)`-periodic `F : ℝ × ℝ → ℝ`. -/
private lemma contDiffAt_comp_arg_prod {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : ∀ θ φ, F (θ + 2 * Real.pi, φ) = F (θ, φ) ∧ F (θ, φ + 2 * Real.pi) = F (θ, φ))
    {z₁₀ z₂₀ : ℂ} (hz₁ : z₁₀ ≠ 0) (hz₂ : z₂₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => F (Complex.arg p.1, Complex.arg p.2)) (z₁₀, z₂₀) := by
  obtain ⟨g₁, hg₁_cd, hg₁_ev⟩ := exists_contDiffAt_arg_lift hz₁
  obtain ⟨g₂, hg₂_cd, hg₂_ev⟩ := exists_contDiffAt_arg_lift hz₂
  have hcd_g : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => F (g₁ p.1, g₂ p.2)) (z₁₀, z₂₀) :=
    hF.contDiffAt.comp (z₁₀, z₂₀)
      ((hg₁_cd.comp (z₁₀, z₂₀) contDiff_fst.contDiffAt).prodMk
        (hg₂_cd.comp (z₁₀, z₂₀) contDiff_snd.contDiffAt))
  refine hcd_g.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₁₀, z₂₀),
      (∃ k₁ : ℤ, Complex.arg p.1 = g₁ p.1 + 2 * Real.pi * (k₁ : ℝ)) ∧
      (∃ k₂ : ℤ, Complex.arg p.2 = g₂ p.2 + 2 * Real.pi * (k₂ : ℝ)) := by
    rw [nhds_prod_eq]; exact hg₁_ev.prod_mk hg₂_ev
  filter_upwards [hev] with p ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  rw [hk₁, hk₂, periodic_int_prod_add_two_pi hper]

/-- Explicit closed-form inverse of `mobiusPsi`:
`mobiusTheta ψ r = ψ - arctan (a sin(2ψ) / (1 + a cos(2ψ)))`. -/
noncomputable def mobiusTheta (ψ r : ℝ) : ℝ :=
  ψ - Real.arctan (haVal r * Real.sin (2 * ψ) / (1 + haVal r * Real.cos (2 * ψ)))

lemma mobiusTheta_denom_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) (ψ : ℝ) :
    0 < 1 + haVal r * Real.cos (2 * ψ) := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  have hcos := Real.neg_one_le_cos (2 * ψ)
  nlinarith

lemma mobiusTheta_periodic_int (ψ r : ℝ) (k : ℤ) :
    mobiusTheta (ψ + 2 * Real.pi * (k : ℝ)) r = mobiusTheta ψ r + 2 * Real.pi * (k : ℝ) := by
  unfold mobiusTheta
  have h1 : 2 * (ψ + 2 * Real.pi * (k : ℝ)) = 2 * ψ + (2 * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

lemma mobiusTheta_mobiusPsi {θ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    mobiusTheta (mobiusPsi θ r) r = θ := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  set a := haVal r
  set c := Real.cos (2 * θ)
  set s := Real.sin (2 * θ)
  set D := 1 - 2 * a * c + a ^ 2
  have hD_pos : 0 < D := poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ)
  have hdenom_pos : 0 < 1 - a * c := mobiusPsi_denom_pos hr0 hr1 θ
  have h1a2_pos : 0 < 1 - a ^ 2 := by nlinarith
  have ⟨hcos, hsin⟩ := mobiusPsi_cos_sin_two (θ := θ) hr0 hr1
  have hden_eq : 1 + a * Real.cos (2 * mobiusPsi θ r) = (1 - a ^ 2) * (1 - a * c) / D := by
    rw [hcos]
    change 1 + a * (((1 + a ^ 2) * c - 2 * a) / D) = (1 - a ^ 2) * (1 - a * c) / D
    field_simp [hD_pos.ne']
    dsimp only [D]; ring
  have hq_eq : a * Real.sin (2 * mobiusPsi θ r) / (1 + a * Real.cos (2 * mobiusPsi θ r)) =
      a * s / (1 - a * c) := by
    rw [hsin, hden_eq]
    change a * ((1 - a ^ 2) * s / D) / ((1 - a ^ 2) * (1 - a * c) / D) = a * s / (1 - a * c)
    field_simp [hD_pos.ne', hdenom_pos.ne', h1a2_pos.ne']
  unfold mobiusTheta
  rw [hq_eq]
  unfold mobiusPsi
  ring

lemma mobiusPsi_mobiusTheta {ψ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    mobiusPsi (mobiusTheta ψ r) r = ψ := by
  have hcont : Continuous (fun θ => mobiusPsi θ r) :=
    mobiusPsi_contDiffOn.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun θ => ⟨Set.mem_univ _, hr0, hr1⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((|ψ - mobiusPsi 0 r| + 1) / (2 * Real.pi))
  have hM_mul : |ψ - mobiusPsi 0 r| + 1 < 2 * Real.pi * (M : ℝ) := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hM; linarith
  have hlo : mobiusPsi (-(2 * Real.pi * (M : ℝ))) r ≤ ψ := by
    have h1 := mobiusPsi_periodic_int 0 r (-(M : ℤ))
    simp only [zero_add, Int.cast_neg, Int.cast_natCast, mul_neg] at h1
    rw [h1]; linarith [(abs_le.mp (le_refl |ψ - mobiusPsi 0 r|)).1]
  have hhi : ψ ≤ mobiusPsi (2 * Real.pi * (M : ℝ)) r := by
    have h1 := mobiusPsi_periodic_int 0 r (M : ℤ)
    simp only [zero_add, Int.cast_natCast] at h1
    rw [h1]; linarith [(abs_le.mp (le_refl |ψ - mobiusPsi 0 r|)).2]
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc
    (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Nat.cast_nonneg M)] :
      -(2 * Real.pi * (M : ℝ)) ≤ 2 * Real.pi * (M : ℝ))
    hcont.continuousOn ⟨hlo, hhi⟩
  rw [← hθ, mobiusTheta_mobiusPsi hr0 hr1]

/-- Any injective continuous linear map `L : ℝ × ℝ →L[ℝ] ℝ × ℝ` is a `ContinuousLinearEquiv`,
with explicit Cramer's rule inverse. -/
private noncomputable def continuousLinearEquiv_of_injective_prod
    (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (hinj : Function.Injective L) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let a := (L (1, 0)).1; let c := (L (1, 0)).2
  let b := (L (0, 1)).1; let d := (L (0, 1)).2
  have hL_apply : ∀ p : ℝ × ℝ, L p = (a * p.1 + b * p.2, c * p.1 + d * p.2) := fun p => by
    have hp : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul]
    ext <;> simp [a, b, c, d] <;> ring
  have hdet : a * d - b * c ≠ 0 := by
    intro h0
    by_cases ha : a = 0 ∧ c = 0
    · have h1 : L (1, 0) = L (0, 0) := by
        rw [hL_apply, hL_apply]; ext <;> simp [ha.1, ha.2]
      have := hinj h1
      have := congrArg Prod.fst this; norm_num at this
    · have hv : L (-d, c) = L (0, 0) ∧ L (-b, a) = L (0, 0) := by
        constructor <;> (rw [hL_apply, hL_apply]; ext <;> simp <;> linarith)
      have h1 := hinj hv.1
      have h2 := hinj hv.2
      have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
      have h2a := congrArg Prod.fst h2; have h2b := congrArg Prod.snd h2
      simp only at h1a h1b h2a h2b
      exact ha ⟨h2b, h1b⟩
  let det := a * d - b * c
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((d / det) • ContinuousLinearMap.fst ℝ ℝ ℝ - (b / det) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((-c / det) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a / det) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdet' : det ≠ 0 := hdet
  have hML : ∀ p : ℝ × ℝ, M (L p) = p := fun p => by
    rw [hL_apply]
    change (d / det * (a * p.1 + b * p.2) - b / det * (c * p.1 + d * p.2),
      -c / det * (a * p.1 + b * p.2) + a / det * (c * p.1 + d * p.2)) = p
    ext <;> (field_simp [hdet']; dsimp only [det]; ring)
  have hLM : ∀ p : ℝ × ℝ, L (M p) = p := fun p => by
    rw [hL_apply]
    change (a * (d / det * p.1 - b / det * p.2) + b * (-c / det * p.1 + a / det * p.2),
      c * (d / det * p.1 - b / det * p.2) + d * (-c / det * p.1 + a / det * p.2)) = p
    ext <;> (field_simp [hdet']; dsimp only [det]; ring)
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap M.toLinearMap
        (LinearMap.ext hLM) (LinearMap.ext hML)
      continuous_toFun := L.continuous
      continuous_invFun := M.continuous }

/-- Explicit formula for the inverse of a lower-triangular `2 × 2` linear map `(x, y) ↦ (x, a x + b y)` with `b ≠ 0`. -/
private noncomputable def lowerTriCLE (a b : ℝ) (hb : b ≠ 0) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-a / b) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 / b) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine
    { toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap M.toLinearMap ?_ ?_
      continuous_toFun := L.continuous
      continuous_invFun := M.continuous }
  · ext
    · simp [L, M]
    · simp [L, M]; field_simp [hb]; ring
    · simp [L, M]
    · simp [L, M]; field_simp [hb]
  · ext
    · simp [L, M]
    · simp [L, M]; field_simp [hb]; ring
    · simp [L, M]
    · simp [L, M]; field_simp [hb]

/-- One-sided ODE uniqueness on `Icc a b` with initial condition at the left endpoint `a`. -/
private lemma ode_unique_Icc_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    {a b : ℝ} (_ : a ≤ b) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Icc a b, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Icc a b, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Icc a b, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc a b, HasDerivAt γ₂ (V (γ₂ t)) t)
    (ha : γ₁ a = γ₂ a) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  have h1_cont : ContinuousOn γ₁ (Icc a b) := fun t ht => (h1_ode t ht).continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn γ₂ (Icc a b) := fun t ht => (h2_ode t ht).continuousAt.continuousWithinAt
  let K : Set E := γ₁ '' Icc a b ∪ γ₂ '' Icc a b
  have hK_comp : IsCompact K := (isCompact_Icc.image_of_continuousOn h1_cont).union
    (isCompact_Icc.image_of_continuousOn h2_cont)
  have hKW : K ⊆ W := Set.union_subset
    (Set.image_subset_iff.mpr h1_mem) (Set.image_subset_iff.mpr h2_mem)
  obtain ⟨r, hr, L, _, hLip⟩ := lipschitzOnWith_of_contDiffOn_one_compact hW hV hK_comp hKW
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {t ∈ Icc a b | γ₁ t ≠ γ₂ t}
  have hSne : S.Nonempty := by rcases hnot with ⟨t, ht, hne⟩; exact ⟨t, ht, hne⟩
  have hSbd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set t₀ := sInf S
  have ht₀_mem : t₀ ∈ Icc a b := by
    refine ⟨le_csInf hSne (fun t ht => ht.1.1), ?_⟩
    rcases hSne with ⟨t, ht⟩
    exact (csInf_le hSbd ht).trans ht.1.2
  have ht₀_eq : γ₁ t₀ = γ₂ t₀ := by
    by_cases hta : t₀ = a
    · rw [hta]; exact ha
    · have hta_lt : a < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm hta)
      have h_left : ∀ s ∈ Ico a t₀, γ₁ s = γ₂ s := by
        intro s hs
        by_contra hne
        exact not_lt_of_ge (csInf_le hSbd ⟨⟨hs.1, le_trans hs.2.le ht₀_mem.2⟩, hne⟩) hs.2
      have hlim1 : Tendsto γ₁ (𝓝[<] t₀) (nhds (γ₁ t₀)) :=
        (h1_ode t₀ ht₀_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto γ₂ (𝓝[<] t₀) (nhds (γ₂ t₀)) :=
        (h2_ode t₀ ht₀_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hev : γ₁ =ᶠ[𝓝[<] t₀] γ₂ := by
        filter_upwards [Ioo_mem_nhdsLT hta_lt] with s hs
        exact h_left s ⟨hs.1.le, hs.2⟩
      exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  have hsub1 : ContinuousAt (fun t => dist (γ₁ t) (γ₁ t₀)) t₀ :=
    (h1_ode t₀ ht₀_mem).continuousAt.dist continuousAt_const
  have hsub2 : ContinuousAt (fun t => dist (γ₂ t) (γ₁ t₀)) t₀ :=
    (h2_ode t₀ ht₀_mem).continuousAt.dist continuousAt_const
  have hball1 : ∀ᶠ t in 𝓝 t₀, dist (γ₁ t) (γ₁ t₀) < r :=
    hsub1.eventually (by simpa [dist_self] using gt_mem_nhds hr)
  have hball2 : ∀ᶠ t in 𝓝 t₀, dist (γ₂ t) (γ₁ t₀) < r :=
    hsub2.eventually (by simpa [ht₀_eq, dist_self] using gt_mem_nhds hr)
  obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff.mp (hball1.and hball2)
  have h_eq_loc : ∀ t ∈ Icc t₀ (min b (t₀ + δ / 2)), γ₁ t = γ₂ t := by
    have hsub_Icc : Icc t₀ (min b (t₀ + δ / 2)) ⊆ Icc a b :=
      fun t ht => ⟨le_trans ht₀_mem.1 ht.1, le_trans ht.2 (min_le_left _ _)⟩
    have hdiff_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := (L : ℝ))
      (a := t₀) (b := min b (t₀ + δ / 2))
      (f := fun t => γ₁ t - γ₂ t) (f' := fun t => V (γ₁ t) - V (γ₂ t))
      ((h1_cont.mono hsub_Icc).sub (h2_cont.mono hsub_Icc))
      (fun t ht => ((h1_ode t (hsub_Icc (Ico_subset_Icc_self ht))).sub
        (h2_ode t (hsub_Icc (Ico_subset_Icc_self ht)))).hasDerivWithinAt)
      (sub_eq_zero.mpr ht₀_eq)
      (fun t ht => by
        have ht_close : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
          have := lt_of_lt_of_le ht.2 (min_le_right _ _)
          linarith
        have ⟨hb1, hb2⟩ := hboth ht_close
        have hK0 : γ₁ t₀ ∈ K := Or.inl ⟨t₀, ht₀_mem, rfl⟩
        have hLip0 := (hLip (γ₁ t₀) hK0).dist_le_mul (γ₁ t) (mem_closedBall.mpr hb1.le)
          (γ₂ t) (mem_closedBall.mpr hb2.le)
        simpa [dist_eq_norm] using hLip0)
    intro t ht
    exact sub_eq_zero.mp (hdiff_zero t ht)
  by_cases htb : t₀ = b
  · rcases hSne with ⟨t, ht, hne⟩
    have hle : b ≤ t := htb ▸ csInf_le hSbd ⟨ht, hne⟩
    have hteq : t = b := le_antisymm ht.2 hle
    exact hne (hteq ▸ htb ▸ ht₀_eq)
  · have hlt : t₀ < min b (t₀ + δ / 2) := lt_min (lt_of_le_of_ne ht₀_mem.2 htb) (by linarith)
    have hge : min b (t₀ + δ / 2) ≤ t₀ := by
      refine le_csInf hSne ?_
      rintro t ⟨ht, hne⟩
      by_contra hlt'
      push Not at hlt'
      have hge0 : t₀ ≤ t := csInf_le hSbd ⟨ht, hne⟩
      exact hne (h_eq_loc t ⟨hge0, hlt'.le⟩)
    linarith

/-- One-sided ODE uniqueness on `Icc a b` with initial condition at the right endpoint `b`. -/
private lemma ode_unique_Icc_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    {a b : ℝ} (_ : a ≤ b) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Icc a b, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Icc a b, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Icc a b, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc a b, HasDerivAt γ₂ (V (γ₂ t)) t)
    (hb : γ₁ b = γ₂ b) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  intro t ht
  have hrev := ode_unique_Icc_left hW hV.neg (a := -b) (b := -a) (by linarith)
    (γ₁ := fun s => γ₁ (-s)) (γ₂ := fun s => γ₂ (-s))
    (fun s hs => h1_mem (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs => h2_mem (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (fun s hs => by
      have h := (h1_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h)
    (fun s hs => by
      have h := (h2_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).scomp s (hasDerivAt_neg s)
      simpa [Function.comp_def] using h)
    (by simp [hb]) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using hrev

/-- ODE uniqueness on `Icc a b` with initial condition at any interior or boundary point `t₀ ∈ Icc a b`. -/
private lemma ode_unique_Icc_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Icc a b, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Icc a b, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Icc a b, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc a b, HasDerivAt γ₂ (V (γ₂ t)) t)
    (h0 : γ₁ t₀ = γ₂ t₀) :
    ∀ t ∈ Icc a b, γ₁ t = γ₂ t := by
  intro t ht
  rcases le_total t₀ t with hle | hge
  · exact ode_unique_Icc_left hW hV ht₀.2
      (fun s hs => h1_mem s ⟨le_trans ht₀.1 hs.1, hs.2⟩)
      (fun s hs => h2_mem s ⟨le_trans ht₀.1 hs.1, hs.2⟩)
      (fun s hs => h1_ode s ⟨le_trans ht₀.1 hs.1, hs.2⟩)
      (fun s hs => h2_ode s ⟨le_trans ht₀.1 hs.1, hs.2⟩)
      h0 t ⟨hle, ht.2⟩
  · exact ode_unique_Icc_right hW hV ht₀.1
      (fun s hs => h1_mem s ⟨hs.1, le_trans hs.2 ht₀.2⟩)
      (fun s hs => h2_mem s ⟨hs.1, le_trans hs.2 ht₀.2⟩)
      (fun s hs => h1_ode s ⟨hs.1, le_trans hs.2 ht₀.2⟩)
      (fun s hs => h2_ode s ⟨hs.1, le_trans hs.2 ht₀.2⟩)
      h0 t ⟨ht.1, hge⟩

/-! ### 2. Abstract `CollarChart` and concrete System 1 (`ℝ³`) & System 2 (`S³`) charts -/

/-- Abstract smooth collar chart on an ambient manifold `M ⊆ Euc n` (`M = Set.univ` for `ℝ³`,
`M = unitSphere 4` for `S³`), packaging the collar map `Ψ`, global ambient inverse coordinates
`(θ_inv, φ_inv, r_inv)` on an open set `U_amb ⊆ Euc n`, the positive speed multiplier `W_speed`,
the exact collar ODE bridge, and the graph torus constructor `mkTorus`. -/
structure CollarChart (n : ℕ) (M : Set (Euc n)) where
  V : Euc n → Euc n
  hV_smooth : ContDiff ℝ ∞ V
  hM_sphere : M = Set.univ ∨ ∀ x ∈ M, ‖x‖ = 1
  Ψ : ℝ → ℝ → ℝ → Euc n
  hΨ_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2) {p | 0 < p.2.2 ∧ p.2.2 < 1 / 4}
  hΨ_mem : ∀ θ φ r, 0 < r → r < 1 / 4 → Ψ θ φ r ∈ M
  hΨ_per : ∀ θ φ r, Ψ (θ + 2 * Real.pi) φ r = Ψ θ φ r ∧ Ψ θ (φ + 2 * Real.pi) r = Ψ θ φ r
  hΨ_inj : ∀ θ₁ φ₁ r₁ θ₂ φ₂ r₂, 0 < r₁ → r₁ < 1 / 4 → 0 < r₂ → r₂ < 1 / 4 →
    Ψ θ₁ φ₁ r₁ = Ψ θ₂ φ₂ r₂ →
    r₁ = r₂ ∧ ∃ k₁ k₂ : ℤ, θ₁ = θ₂ + 2 * Real.pi * (k₁ : ℝ) ∧ φ₁ = φ₂ + 2 * Real.pi * (k₂ : ℝ)
  U_amb : Set (Euc n)
  hU_open : IsOpen U_amb
  hΨ_in_U : ∀ θ φ r, 0 < r → r < 1 / 4 → Ψ θ φ r ∈ U_amb
  θ_inv : Euc n → ℝ
  φ_inv : Euc n → ℝ
  r_inv : Euc n → ℝ
  hr_inv_smooth : ContDiffOn ℝ ∞ r_inv U_amb
  hr_inv_range : ∀ p ∈ U_amb, 0 < r_inv p ∧ r_inv p < 1 / 4
  hcomp_inv_smooth : ∀ {F : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ F →
    (∀ θ φ, F (θ + 2 * Real.pi, φ) = F (θ, φ) ∧ F (θ, φ + 2 * Real.pi) = F (θ, φ)) →
    ContDiffOn ℝ ∞ (fun p => F (θ_inv p, φ_inv p)) U_amb
  hr_inv_Ψ : ∀ θ φ r, 0 < r → r < 1 / 4 → r_inv (Ψ θ φ r) = r
  hθφ_inv_Ψ : ∀ θ φ r, 0 < r → r < 1 / 4 →
    ∃ k₁ k₂ : ℤ, θ_inv (Ψ θ φ r) = θ + 2 * Real.pi * (k₁ : ℝ) ∧
      φ_inv (Ψ θ φ r) = φ + 2 * Real.pi * (k₂ : ℝ)
  hΨ_inv_eq : ∀ p ∈ U_amb, p ∈ M → Ψ (θ_inv p) (φ_inv p) (r_inv p) = p
  hambient_sub_range : ∀ θ φ r, 0 < r → r < 1 / 4 → ∀ v ∈ ambientTangent M (Ψ θ φ r),
    ∃ a b c : ℝ, v = fderiv ℝ (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2) (θ, φ, r) (a, b, c)
  W_speed : ℝ → ℝ → ℝ → ℝ
  hW_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => W_speed p.1 p.2.1 p.2.2) {p | 0 < p.2.2 ∧ p.2.2 < 1 / 4}
  hW_per : ∀ θ φ r, W_speed (θ + 2 * Real.pi) φ r = W_speed θ φ r ∧
    W_speed θ (φ + 2 * Real.pi) r = W_speed θ φ r
  hW_pos : ∀ θ φ r, 0 < r → r < 1 / 4 → 0 < W_speed θ φ r
  F_φ : ℝ → ℝ → ℝ → ℝ
  F_r : ℝ → ℝ → ℝ → ℝ
  hode : ∀ {θ φ r : ℝ → ℝ} {t : ℝ}, 0 < r t → r t < 1 / 4 →
    HasDerivAt θ (W_speed (θ t) (φ t) (r t)) t →
    HasDerivAt φ (W_speed (θ t) (φ t) (r t) * F_φ (θ t) (φ t) (r t)) t →
    HasDerivAt r (W_speed (θ t) (φ t) (r t) * F_r (θ t) (φ t) (r t)) t →
    HasDerivAt (fun s => Ψ (θ s) (φ s) (r s)) (V (Ψ (θ t) (φ t) (r t))) t
  mkTorus : (R : ℝ × ℝ → ℝ) → ContDiff ℝ ∞ R →
    (∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ)) →
    (∀ θ φ, 0 < R (θ, φ) ∧ R (θ, φ) < 1 / 4) →
    EmbeddedTorus ∞ 2 n M
  hmkTorus_param : ∀ R h1 h2 h3 v,
    (mkTorus R h1 h2 h3).param v = Ψ (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
      (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1))

lemma CollarChart.hΨ_per_int {n : ℕ} {M : Set (Euc n)} (chart : CollarChart n M)
    (θ φ r : ℝ) (k₁ k₂ : ℤ) :
    chart.Ψ (θ + 2 * Real.pi * (k₁ : ℝ)) (φ + 2 * Real.pi * (k₂ : ℝ)) r = chart.Ψ θ φ r := by
  have h1 : ∀ (a b : ℝ) (k : ℤ), chart.Ψ (a + 2 * Real.pi * (k : ℝ)) b r = chart.Ψ a b r := by
    intro a b k
    have hsub : ∀ y : ℝ, chart.Ψ (y - 2 * Real.pi) b r = chart.Ψ y b r := fun y => by
      have := (chart.hΨ_per (y - 2 * Real.pi) b r).1; rw [sub_add_cancel] at this; exact this.symm
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show a + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ) = (a + 2 * Real.pi * ((m : ℤ) : ℝ)) + 2 * Real.pi by
          push_cast; ring, (chart.hΨ_per _ _ _).1, ih]
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show a + 2 * Real.pi * ((-(m + 1 : ℕ) : ℤ) : ℝ) = (a + 2 * Real.pi * ((-(m : ℕ) : ℤ) : ℝ)) - 2 * Real.pi by
          push_cast; ring, hsub, ih]
  have h2 : ∀ (a b : ℝ) (k : ℤ), chart.Ψ a (b + 2 * Real.pi * (k : ℝ)) r = chart.Ψ a b r := by
    intro a b k
    have hsub : ∀ y : ℝ, chart.Ψ a (y - 2 * Real.pi) r = chart.Ψ a y r := fun y => by
      have := (chart.hΨ_per a (y - 2 * Real.pi) r).2; rw [sub_add_cancel] at this; exact this.symm
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show b + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ) = (b + 2 * Real.pi * ((m : ℤ) : ℝ)) + 2 * Real.pi by
          push_cast; ring, (chart.hΨ_per _ _ _).2, ih]
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show b + 2 * Real.pi * ((-(m + 1 : ℕ) : ℤ) : ℝ) = (b + 2 * Real.pi * ((-(m : ℕ) : ℤ) : ℝ)) - 2 * Real.pi by
          push_cast; ring, hsub, ih]
  exact (h1 _ _ k₁).trans (h2 _ _ k₂)

lemma CollarChart.hW_per_int {n : ℕ} {M : Set (Euc n)} (chart : CollarChart n M)
    (θ φ r : ℝ) (k₁ k₂ : ℤ) :
    chart.W_speed (θ + 2 * Real.pi * (k₁ : ℝ)) (φ + 2 * Real.pi * (k₂ : ℝ)) r = chart.W_speed θ φ r :=
  periodic_int_prod_add_two_pi (F := fun p => chart.W_speed p.1 p.2 r)
    (fun a b => chart.hW_per a b r) θ φ k₁ k₂

/-- Concrete System 1 collar chart for `polyField3D c` on `ℝ³` (`M = Set.univ`). -/
noncomputable def collarChart1 (c : ℝ) : CollarChart 3 Set.univ where
  V := (polyField3D c).eval
  hV_smooth := ODEFlows.PolyVectorField.contDiff (polyField3D c)
  hM_sphere := Or.inl rfl
  Ψ := collarMap1
  hΨ_smooth := collarMap1_contDiffOn.mono fun p hp => abs_lt.mpr ⟨by linarith [hp.1], hp.2⟩
  hΨ_mem _ _ _ _ _ := Set.mem_univ _
  hΨ_per := collarMap1_periodic
  hΨ_inj _ _ _ _ _ _ h1 h2 h3 h4 heq :=
    collarMap1_injective_mod (abs_lt.mpr ⟨by linarith, h2⟩) (abs_lt.mpr ⟨by linarith, h4⟩) heq
  U_amb := {p : Euc 3 | 0 < valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) ∧
    valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) < 1 / 4}
  hU_open := by
    have hcont : Continuous (fun p : Euc 3 => valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)) := by
      unfold valR valV valU valB
      have hp : ∀ i : Fin 3, Continuous (fun p : Euc 3 => p.ofLp i) :=
        fun i => (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).continuous
      exact (((((hp 0).pow 2).add ((hp 1).pow 2)).sub continuous_const).pow 2 |>.add
        ((hp 2).pow 2)).sub continuous_const
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  hΨ_in_U θ φ r hr0 hr1 := by
    have hr_abs : |r| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
    change 0 < valR _ _ _ ∧ valR _ _ _ < 1 / 4
    rw [collarMap1_valR hr_abs]
    exact ⟨hr0, hr1⟩
  θ_inv p := Complex.arg (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ)
  φ_inv p := Complex.arg (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ)
  r_inv p := valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)
  hr_inv_smooth := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 => p.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).contDiff
    have hcd : ContDiff ℝ ∞ (fun p : Euc 3 => valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)) := by
      unfold valR valV valU valB
      exact (((((hp 0).pow 2).add ((hp 1).pow 2)).sub contDiff_const).pow 2 |>.add
        ((hp 2).pow 2)).sub contDiff_const
    exact hcd.contDiffOn
  hr_inv_range _ hp := hp
  hcomp_inv_smooth {F} hF hFper := by
    intro p hp
    have hr_abs : |valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)| < 1 / 4 :=
      abs_lt.mpr ⟨by linarith [hp.1], hp.2⟩
    have ⟨hVpos, hBpos⟩ := collar_V_B_pos (lt_trans hr_abs (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    have hz₁_ne : (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      unfold valB at hBpos; rw [hre, him] at hBpos; norm_num at hBpos
    have hz₂_ne : (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      unfold valV at hVpos; rw [hre, him] at hVpos; norm_num at hVpos
    have hpr : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : Euc 3 => q.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).contDiff
    have hU_cd : ContDiff ℝ ∞ (fun q : Euc 3 => valU (q.ofLp 0) (q.ofLp 1)) := by
      unfold valU valB; exact (((hpr 0).pow 2).add ((hpr 1).pow 2)).sub contDiff_const
    have hz1_cd : ContDiff ℝ ∞ (fun q : Euc 3 => (⟨q.ofLp 0, q.ofLp 1⟩ : ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        ((Complex.ofRealCLM.contDiff.comp (hpr 0)).add
          ((Complex.ofRealCLM.contDiff.comp (hpr 1)).mul (contDiff_const (c := Complex.I)))).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by apply Complex.ext <;> simp)
    have hz2_cd : ContDiff ℝ ∞ (fun q : Euc 3 => (⟨valU (q.ofLp 0) (q.ofLp 1), q.ofLp 2⟩ : ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        ((Complex.ofRealCLM.contDiff.comp hU_cd).add
          ((Complex.ofRealCLM.contDiff.comp (hpr 2)).mul (contDiff_const (c := Complex.I)))).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by apply Complex.ext <;> simp)
    have hcomp := (contDiffAt_comp_arg_prod hF hFper hz₁_ne hz₂_ne).comp p
      (hz1_cd.prodMk hz2_cd).contDiffAt
    exact hcomp.contDiffWithinAt
  hr_inv_Ψ θ φ r hr0 hr1 := collarMap1_valR (abs_lt.mpr ⟨by linarith, hr1⟩)
  hθφ_inv_Ψ θ φ r hr0 hr1 := by
    have hr_abs : |r| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
    set p := collarMap1 θ φ r
    have hrew := collarMap1_eq_of_arg (p := p) (by rw [collarMap1_valR hr_abs]; exact hr_abs)
    dsimp only at hrew
    rw [collarMap1_valR hr_abs] at hrew
    exact (collarMap1_injective_mod hr_abs hr_abs hrew).2
  hΨ_inv_eq p hp _ := collarMap1_eq_of_arg (abs_lt.mpr ⟨by linarith [hp.1], hp.2⟩)
  hambient_sub_range θ φ r hr0 hr1 v _ := by
    have hr_abs : |r| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
    have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux hr_abs φ
    have ⟨hB_eq, hU_eq, hV_eq, _⟩ := collarMap1_vals (θ := θ) (φ := φ) hr_abs
    set p := collarMap1 θ φ r
    set X := p.ofLp 0; set Y := p.ofLp 1; set Z := p.ofLp 2
    set B := valB X Y; set U := valU X Y; set V := valV X Y Z
    have hB_pos : 0 < B := by linarith
    have hV_pos : 0 < V := by linarith
    set a : ℝ := (X * v.ofLp 1 - Y * v.ofLp 0) / B
    set b : ℝ := (U * v.ofLp 2 - Z * (2 * X * v.ofLp 0 + 2 * Y * v.ofLp 1)) / V
    set c_r : ℝ := 2 * U * (2 * X * v.ofLp 0 + 2 * Y * v.ofLp 1) + 2 * Z * v.ofLp 2
    refine ⟨a, b, c_r, ?_⟩
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | |q.2.2| < 1 / 4} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => collarMap1 q.1 q.2.1 q.2.2) (θ, φ, r) :=
      (collarMap1_contDiffOn.differentiableOn (by simp) _ hr_abs).differentiableAt (hopen.mem_nhds hr_abs)
    have h1_d : HasDerivAt (fun t : ℝ => θ + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add θ
    have h2_d : HasDerivAt (fun t : ℝ => φ + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add φ
    have h3_d : HasDerivAt (fun t : ℝ => r + t * c_r) c_r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c_r).const_add r
    have hline : HasDerivAt (fun t : ℝ => (θ + t * a, φ + t * b, r + t * c_r)) (a, b, c_r) 0 :=
      h1_d.prodMk (h2_d.prodMk h3_d)
    have hfd_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => collarMap1 q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap1 q.1 q.2.1 q.2.2) (θ, φ, r))
        (θ + 0 * a, φ + 0 * b, r + 0 * c_r) := by simpa using hdiff.hasFDerivAt
    have hd1 : HasDerivAt (fun t : ℝ => collarMap1 (θ + t * a) (φ + t * b) (r + t * c_r))
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap1 q.1 q.2.1 q.2.2) (θ, φ, r) (a, b, c_r)) 0 := by
      simpa [Function.comp_def] using hfd_at.comp_hasDerivAt 0 hline
    have ⟨hd2, hC1, _, hC2, hC3⟩ := hasDerivAt_collarMap1
      (θ := fun t => θ + t * a) (φ := fun t => φ + t * b) (r := fun t => r + t * c_r) (t := 0)
      (by simpa using hr_abs) h1_d h2_d h3_d
    set w := fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap1 q.1 q.2.1 q.2.2) (θ, φ, r) (a, b, c_r)
    have hw_eq := hd1.unique hd2
    simp only [zero_mul, add_zero] at hw_eq hC1 hC2 hC3
    have h1 : X * w.ofLp 1 - Y * w.ofLp 0 = X * v.ofLp 1 - Y * v.ofLp 0 := by
      rw [hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change (collarMap1 θ φ r).ofLp 0 * _ - (collarMap1 θ φ r).ofLp 1 * _ = _
      rw [hC1]
      change B * a = X * v.ofLp 1 - Y * v.ofLp 0
      dsimp only [a]; exact mul_div_cancel₀ _ hB_pos.ne'
    have h2 : U * w.ofLp 2 - Z * (2 * X * w.ofLp 0 + 2 * Y * w.ofLp 1) =
        U * v.ofLp 2 - Z * (2 * X * v.ofLp 0 + 2 * Y * v.ofLp 1) := by
      rw [hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change valU (collarMap1 θ φ r |>.ofLp 0) (collarMap1 θ φ r |>.ofLp 1) * _ -
        (collarMap1 θ φ r).ofLp 2 * (2 * (collarMap1 θ φ r).ofLp 0 * _ + 2 * (collarMap1 θ φ r).ofLp 1 * _) = _
      rw [hC2]
      change V * b = U * v.ofLp 2 - Z * (2 * X * v.ofLp 0 + 2 * Y * v.ofLp 1)
      dsimp only [b]; exact mul_div_cancel₀ _ hV_pos.ne'
    have h3 : 2 * U * (2 * X * w.ofLp 0 + 2 * Y * w.ofLp 1) + 2 * Z * w.ofLp 2 =
        2 * U * (2 * X * v.ofLp 0 + 2 * Y * v.ofLp 1) + 2 * Z * v.ofLp 2 := by
      rw [hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change 2 * valU (collarMap1 θ φ r |>.ofLp 0) (collarMap1 θ φ r |>.ofLp 1) *
        (2 * (collarMap1 θ φ r).ofLp 0 * _ + 2 * (collarMap1 θ φ r).ofLp 1 * _) +
        2 * (collarMap1 θ φ r).ofLp 2 * _ = _
      rw [hC3]
    set ΔX := v.ofLp 0 - w.ofLp 0; set ΔY := v.ofLp 1 - w.ofLp 1; set ΔZ := v.ofLp 2 - w.ofLp 2
    set ΔB := 2 * X * ΔX + 2 * Y * ΔY
    have e1 : X * ΔY - Y * ΔX = 0 := by dsimp only [ΔX, ΔY]; linarith
    have e2 : U * ΔZ - Z * ΔB = 0 := by dsimp only [ΔZ, ΔB, ΔX, ΔY]; linarith
    have e3 : U * ΔB + Z * ΔZ = 0 := by dsimp only [ΔZ, ΔB, ΔX, ΔY]; linarith
    have hV_id : U ^ 2 + Z ^ 2 = V := rfl
    have hB_id : X ^ 2 + Y ^ 2 = B := rfl
    have hΔZ : ΔZ = 0 := (mul_eq_zero.mp (by rw [← hV_id]; linear_combination U * e2 + Z * e3)).resolve_left hV_pos.ne'
    have hΔB : ΔB = 0 := (mul_eq_zero.mp (by rw [← hV_id]; linear_combination -Z * e2 + U * e3)).resolve_left hV_pos.ne'
    have e4 : X * ΔX + Y * ΔY = 0 := by dsimp only [ΔB] at hΔB; linarith
    have hΔX : ΔX = 0 := (mul_eq_zero.mp (by rw [← hB_id]; linear_combination -Y * e1 + X * e4)).resolve_left hB_pos.ne'
    have hΔY : ΔY = 0 := (mul_eq_zero.mp (by rw [← hB_id]; linear_combination X * e1 + Y * e4)).resolve_left hB_pos.ne'
    ext i; fin_cases i
    · exact sub_eq_zero.mp hΔX
    · exact sub_eq_zero.mp hΔY
    · exact sub_eq_zero.mp hΔZ
  W_speed θ φ r :=
    valW ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1) ((collarMap1 θ φ r).ofLp 2)
  hW_smooth := by
    have hvalW_cd : ContDiff ℝ ∞ (fun p : Euc 3 => valW (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)) := by
      have hp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 => p.ofLp i) :=
        fun i => (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).contDiff
      unfold valW valDPlus valDMinus valA valR valV valU valB
      fun_prop
    exact hvalW_cd.comp_contDiffOn (collarMap1_contDiffOn.mono fun p hp => abs_lt.mpr ⟨by linarith [hp.1], hp.2⟩)
  hW_per θ φ r := by
    constructor
    · rw [(collarMap1_periodic θ φ r).1]
    · rw [(collarMap1_periodic θ φ r).2]
  hW_pos _ _ _ hr0 hr1 := valW_collarMap1_pos hr0 hr1
  F_φ _ _ r := 1 / r
  F_r θ φ r := collarDrift1 θ φ r c
  hode hr0 hr1 hθ hφ hrd :=
    polyField3D_collar_ode hr0 hr1 hθ (hφ.congr_deriv (by ring)) hrd
  mkTorus R h1 h2 h3 :=
    collarTorus1 R h1 h2 (fun θ φ => abs_lt.mpr ⟨by linarith [(h3 θ φ).1], (h3 θ φ).2⟩)
  hmkTorus_param _ _ _ _ _ := rfl

/-- Ambient radial coordinate `r₂(p) = (x₁² + y₁² - x₂² - y₂²) / (x₁² + y₁² + x₂² + y₂²)` on `ℝ⁴`
(agrees with `hrVal x₁ y₁ = 2(x₁² + y₁²) - 1` on `S³`). -/
noncomputable def rAmb2 (p : Euc 4) : ℝ :=
  ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 - (p.ofLp 2) ^ 2 - (p.ofLp 3) ^ 2) /
    ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 + (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2)

/-- Concrete System 2 collar chart for `hopfPolyField c` on `S³ ⊂ ℝ⁴` (`M = unitSphere 4`). -/
noncomputable def collarChart2 (c : ℝ) : CollarChart 4 (unitSphere 4) where
  V := (hopfPolyField c).eval
  hV_smooth := ODEFlows.PolyVectorField.contDiff (hopfPolyField c)
  hM_sphere := Or.inr fun _ hx => hx
  Ψ := collarMap2
  hΨ_smooth := by
    have hpsi : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => mobiusPsi p.1 p.2.2) {p | 0 < p.2.2 ∧ p.2.2 < 1 / 4} :=
      mobiusPsi_contDiffOn.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        fun p hp => ⟨Set.mem_univ _, hp.1, hp.2⟩
    exact hopfMap_contDiffOn.comp (hpsi.prodMk
      ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn))
      fun p ⟨h1, h2⟩ => by change |p.2.2| < 1; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  hΨ_mem _ _ _ hr0 hr1 := hopfMap_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)
  hΨ_per θ φ r := by
    constructor
    · unfold collarMap2
      rw [mobiusPsi_periodic]
      simpa using hopfMap_periodic_int (mobiusPsi θ r) φ r 1 0
    · unfold collarMap2
      simpa using hopfMap_periodic_int (mobiusPsi θ r) φ r 0 1
  hΨ_inj θ₁ φ₁ r₁ θ₂ φ₂ r₂ h1 h2 h3 h4 heq := by
    obtain ⟨hr_eq, k₁, k₂, hk₁, hk₂⟩ := hopfMap_injective_mod
      (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩) heq
    subst hr_eq
    rw [← mobiusPsi_periodic_int] at hk₁
    exact ⟨rfl, k₁, k₂, (mobiusPsi_strictMono h1 h2).injective hk₁, hk₂⟩
  U_amb := {p : Euc 4 | 0 < (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ∧
    0 < (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2 ∧ 0 < rAmb2 p ∧ rAmb2 p < 1 / 4}
  hU_open := by
    have hp : ∀ i : Fin 4, Continuous (fun p : Euc 4 => p.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ).continuous
    have hs1 : Continuous (fun p : Euc 4 => (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) :=
      ((hp 0).pow 2).add ((hp 1).pow 2)
    have hs2 : Continuous (fun p : Euc 4 => (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2) :=
      ((hp 2).pow 2).add ((hp 3).pow 2)
    have hU0 : IsOpen {p : Euc 4 | 0 < (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ∧
        0 < (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2} :=
      (isOpen_lt continuous_const hs1).inter (isOpen_lt continuous_const hs2)
    have hr_cont : ContinuousOn rAmb2 {p : Euc 4 | 0 < (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ∧
        0 < (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2} := by
      unfold rAmb2
      refine ContinuousOn.div ?_ ?_ (fun p hp => by linarith [hp.1, hp.2])
      · exact (((((hp 0).pow 2).add ((hp 1).pow 2)).sub ((hp 2).pow 2)).sub ((hp 3).pow 2)).continuousOn
      · exact (((((hp 0).pow 2).add ((hp 1).pow 2)).add ((hp 2).pow 2)).add ((hp 3).pow 2)).continuousOn
    have heq : {p : Euc 4 | 0 < (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ∧
        0 < (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2 ∧ 0 < rAmb2 p ∧ rAmb2 p < 1 / 4} =
        {p : Euc 4 | 0 < (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 ∧
          0 < (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2} ∩ rAmb2 ⁻¹' Set.Ioo 0 (1 / 4) := by
      ext p; simp [Set.mem_Ioo, and_assoc]
    rw [heq]
    exact hr_cont.isOpen_inter_preimage hU0 isOpen_Ioo
  hΨ_in_U θ φ r hr0 hr1 := by
    have hs1 : ((collarMap2 θ φ r).ofLp 0) ^ 2 + ((collarMap2 θ φ r).ofLp 1) ^ 2 = (1 + r) / 2 := by
      have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      unfold hrVal at h; unfold collarMap2; linarith
    have hs2 : ((collarMap2 θ φ r).ofLp 2) ^ 2 + ((collarMap2 θ φ r).ofLp 3) ^ 2 = (1 - r) / 2 := by
      have hsph : ‖collarMap2 θ φ r‖ = 1 := hopfMap_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hsq : ‖collarMap2 θ φ r‖ ^ 2 = ((collarMap2 θ φ r).ofLp 0) ^ 2 + ((collarMap2 θ φ r).ofLp 1) ^ 2 +
          ((collarMap2 θ φ r).ofLp 2) ^ 2 + ((collarMap2 θ φ r).ofLp 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      rw [hsph] at hsq; linarith
    have hr_eq : rAmb2 (collarMap2 θ φ r) = r := by
      unfold rAmb2
      have hnum : (collarMap2 θ φ r).ofLp 0 ^ 2 + (collarMap2 θ φ r).ofLp 1 ^ 2 -
          (collarMap2 θ φ r).ofLp 2 ^ 2 - (collarMap2 θ φ r).ofLp 3 ^ 2 = r := by linarith
      have hden : (collarMap2 θ φ r).ofLp 0 ^ 2 + (collarMap2 θ φ r).ofLp 1 ^ 2 +
          (collarMap2 θ φ r).ofLp 2 ^ 2 + (collarMap2 θ φ r).ofLp 3 ^ 2 = 1 := by linarith
      rw [hnum, hden, div_one]
    exact ⟨by linarith, by linarith, by rw [hr_eq]; exact hr0, by rw [hr_eq]; exact hr1⟩
  θ_inv p := mobiusTheta (Complex.arg (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ)) (rAmb2 p)
  φ_inv p := Complex.arg (⟨p.ofLp 2, p.ofLp 3⟩ : ℂ)
  r_inv := rAmb2
  hr_inv_smooth := by
    intro p hp
    have hpr : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc 4 => q.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ).contDiff
    have hnum : ContDiff ℝ ∞ (fun q : Euc 4 =>
        (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2 - (q.ofLp 2) ^ 2 - (q.ofLp 3) ^ 2) :=
      ((((hpr 0).pow 2).add ((hpr 1).pow 2)).sub ((hpr 2).pow 2)).sub ((hpr 3).pow 2)
    have hden : ContDiff ℝ ∞ (fun q : Euc 4 =>
        (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2 + (q.ofLp 2) ^ 2 + (q.ofLp 3) ^ 2) :=
      ((((hpr 0).pow 2).add ((hpr 1).pow 2)).add ((hpr 2).pow 2)).add ((hpr 3).pow 2)
    exact (hnum.contDiffAt.div hden.contDiffAt (by linarith [hp.1, hp.2.1])).contDiffWithinAt
  hr_inv_range _ hp := ⟨hp.2.2.1, hp.2.2.2⟩
  hcomp_inv_smooth {F} hF hFper := by
    intro p hp
    have hz₁_ne : (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      have := hp.1; rw [hre, him] at this; norm_num at this
    have hz₂_ne : (⟨p.ofLp 2, p.ofLp 3⟩ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
      simp only [Complex.zero_re, Complex.zero_im] at hre him
      have := hp.2.1; rw [hre, him] at this; norm_num at this
    obtain ⟨g₁, hg₁_cd, hg₁_ev⟩ := exists_contDiffAt_arg_lift hz₁_ne
    obtain ⟨g₂, hg₂_cd, hg₂_ev⟩ := exists_contDiffAt_arg_lift hz₂_ne
    have hpr : ∀ i : Fin 4, ContDiff ℝ ∞ (fun q : Euc 4 => q.ofLp i) :=
      fun i => (EuclideanSpace.proj i : Euc 4 →L[ℝ] ℝ).contDiff
    have hz1_cd : ContDiff ℝ ∞ (fun q : Euc 4 => (⟨q.ofLp 0, q.ofLp 1⟩ : ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        ((Complex.ofRealCLM.contDiff.comp (hpr 0)).add
          ((Complex.ofRealCLM.contDiff.comp (hpr 1)).mul (contDiff_const (c := Complex.I)))).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by apply Complex.ext <;> simp)
    have hz2_cd : ContDiff ℝ ∞ (fun q : Euc 4 => (⟨q.ofLp 2, q.ofLp 3⟩ : ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun q =>
        ((Complex.ofRealCLM.contDiff.comp (hpr 2)).add
          ((Complex.ofRealCLM.contDiff.comp (hpr 3)).mul (contDiff_const (c := Complex.I)))).contDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by apply Complex.ext <;> simp)
    have hr_cd : ContDiffAt ℝ ∞ rAmb2 p := by
      unfold rAmb2
      refine ((((((hpr 0).pow 2).add ((hpr 1).pow 2)).sub ((hpr 2).pow 2)).sub ((hpr 3).pow 2)).contDiffAt).div
        ((((((hpr 0).pow 2).add ((hpr 1).pow 2)).add ((hpr 2).pow 2)).add ((hpr 3).pow 2)).contDiffAt)
        (by linarith [hp.1, hp.2.1])
    have hg1_p : ContDiffAt ℝ ∞ (fun q : Euc 4 => g₁ ⟨q.ofLp 0, q.ofLp 1⟩) p :=
      hg₁_cd.comp p hz1_cd.contDiffAt
    have hg2_p : ContDiffAt ℝ ∞ (fun q : Euc 4 => g₂ ⟨q.ofLp 2, q.ofLp 3⟩) p :=
      hg₂_cd.comp p hz2_cd.contDiffAt
    -- mobiusTheta (g₁ z₁) (rAmb2 q) is C^∞ at p
    have hha_cd : ContDiffAt ℝ ∞ (fun q : Euc 4 => haVal (rAmb2 q)) p := by
      unfold haVal; exact (contDiffAt_const.add hr_cd).mul ((contDiffAt_const.sub hr_cd).pow 2)
    have h2g1 : ContDiffAt ℝ ∞ (fun q : Euc 4 => 2 * g₁ ⟨q.ofLp 0, q.ofLp 1⟩) p :=
      contDiffAt_const.mul hg1_p
    have hden_ne : 1 + haVal (rAmb2 p) * Real.cos (2 * g₁ ⟨p.ofLp 0, p.ofLp 1⟩) ≠ 0 :=
      (mobiusTheta_denom_pos hp.2.2.1 hp.2.2.2 _).ne'
    have hmth_cd : ContDiffAt ℝ ∞ (fun q : Euc 4 => mobiusTheta (g₁ ⟨q.ofLp 0, q.ofLp 1⟩) (rAmb2 q)) p := by
      unfold mobiusTheta
      exact hg1_p.sub (Real.contDiff_arctan.contDiffAt.comp p
        ((hha_cd.mul (Real.contDiff_sin.contDiffAt.comp p h2g1)).div
          (contDiffAt_const.add (hha_cd.mul (Real.contDiff_cos.contDiffAt.comp p h2g1))) hden_ne))
    have hcd_all : ContDiffAt ℝ ∞ (fun q : Euc 4 =>
        F (mobiusTheta (g₁ ⟨q.ofLp 0, q.ofLp 1⟩) (rAmb2 q), g₂ ⟨q.ofLp 2, q.ofLp 3⟩)) p :=
      hF.contDiffAt.comp p (hmth_cd.prodMk hg2_p)
    refine (hcd_all.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hev1 := hz1_cd.continuous.continuousAt.eventually hg₁_ev
    have hev2 := hz2_cd.continuous.continuousAt.eventually hg₂_ev
    filter_upwards [hev1, hev2] with q ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    rw [hk₁, hk₂, mobiusTheta_periodic_int, periodic_int_prod_add_two_pi hFper]
  hr_inv_Ψ θ φ r hr0 hr1 := by
    have hs1 : ((collarMap2 θ φ r).ofLp 0) ^ 2 + ((collarMap2 θ φ r).ofLp 1) ^ 2 = (1 + r) / 2 := by
      have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      unfold hrVal at h; unfold collarMap2; linarith
    have hs2 : ((collarMap2 θ φ r).ofLp 2) ^ 2 + ((collarMap2 θ φ r).ofLp 3) ^ 2 = (1 - r) / 2 := by
      have hsph : ‖collarMap2 θ φ r‖ = 1 := hopfMap_mem_sphere (abs_lt.mpr ⟨by linarith, by linarith⟩)
      have hsq : ‖collarMap2 θ φ r‖ ^ 2 = ((collarMap2 θ φ r).ofLp 0) ^ 2 + ((collarMap2 θ φ r).ofLp 1) ^ 2 +
          ((collarMap2 θ φ r).ofLp 2) ^ 2 + ((collarMap2 θ φ r).ofLp 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      rw [hsph] at hsq; linarith
    unfold rAmb2
    have hnum : (collarMap2 θ φ r).ofLp 0 ^ 2 + (collarMap2 θ φ r).ofLp 1 ^ 2 -
        (collarMap2 θ φ r).ofLp 2 ^ 2 - (collarMap2 θ φ r).ofLp 3 ^ 2 = r := by linarith
    have hden : (collarMap2 θ φ r).ofLp 0 ^ 2 + (collarMap2 θ φ r).ofLp 1 ^ 2 +
        (collarMap2 θ φ r).ofLp 2 ^ 2 + (collarMap2 θ φ r).ofLp 3 ^ 2 = 1 := by linarith
    rw [hnum, hden, div_one]
  hθφ_inv_Ψ θ φ r hr0 hr1 := by
    set p := collarMap2 θ φ r
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs1_pos : 0 < Real.sqrt ((1 + r) / 2) := Real.sqrt_pos.mpr (by linarith)
    have hs2_pos : 0 < Real.sqrt ((1 - r) / 2) := Real.sqrt_pos.mpr (by linarith)
    set z₁ : ℂ := ⟨p.ofLp 0, p.ofLp 1⟩
    set z₂ : ℂ := ⟨p.ofLp 2, p.ofLp 3⟩
    have hz₁_norm : ‖z₁‖ = Real.sqrt ((1 + r) / 2) := by
      have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) hr_abs
      unfold hrVal at h
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; change p.ofLp 0 * p.ofLp 0 + p.ofLp 1 * p.ofLp 1 = (1 + r) / 2
      dsimp only [p, collarMap2] at *; nlinarith
    have hz₂_norm : ‖z₂‖ = Real.sqrt ((1 - r) / 2) := by
      have hsph : ‖p‖ = 1 := hopfMap_mem_sphere hr_abs
      have hsq : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      have h1 : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = (1 + r) / 2 := by
        have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) hr_abs
        unfold hrVal at h; dsimp only [p, collarMap2] at *; linarith
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1; change p.ofLp 2 * p.ofLp 2 + p.ofLp 3 * p.ofLp 3 = (1 - r) / 2
      rw [hsph] at hsq; nlinarith
    have hz₁_ne : z₁ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₁_norm; linarith
    have hz₂_ne : z₂ ≠ 0 := by intro h0; rw [h0, norm_zero] at hz₂_norm; linarith
    have hc1 : Real.cos (Complex.arg z₁) = Real.cos (mobiusPsi θ r) := by
      rw [Complex.cos_arg hz₁_ne, hz₁_norm]
      change Real.sqrt ((1 + r) / 2) * Real.cos (mobiusPsi θ r) / Real.sqrt ((1 + r) / 2) = _
      exact mul_div_cancel_left₀ _ hs1_pos.ne'
    have hs1 : Real.sin (Complex.arg z₁) = Real.sin (mobiusPsi θ r) := by
      rw [Complex.sin_arg, hz₁_norm]
      change Real.sqrt ((1 + r) / 2) * Real.sin (mobiusPsi θ r) / Real.sqrt ((1 + r) / 2) = _
      exact mul_div_cancel_left₀ _ hs1_pos.ne'
    have hc2 : Real.cos (Complex.arg z₂) = Real.cos φ := by
      rw [Complex.cos_arg hz₂_ne, hz₂_norm]
      change Real.sqrt ((1 - r) / 2) * Real.cos φ / Real.sqrt ((1 - r) / 2) = _
      exact mul_div_cancel_left₀ _ hs2_pos.ne'
    have hs2 : Real.sin (Complex.arg z₂) = Real.sin φ := by
      rw [Complex.sin_arg, hz₂_norm]
      change Real.sqrt ((1 - r) / 2) * Real.sin φ / Real.sqrt ((1 - r) / 2) = _
      exact mul_div_cancel_left₀ _ hs2_pos.ne'
    obtain ⟨k₁, hk₁⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq hc1 hs1
    obtain ⟨k₂, hk₂⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq hc2 hs2
    have hr_eq : rAmb2 p = r := by
      have h1 : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = (1 + r) / 2 := by
        have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) hr_abs
        unfold hrVal at h; dsimp only [p, collarMap2] at *; linarith
      have hsph : ‖p‖ = 1 := hopfMap_mem_sphere hr_abs
      have hsq : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      rw [hsph] at hsq
      unfold rAmb2
      have hnum : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 - p.ofLp 2 ^ 2 - p.ofLp 3 ^ 2 = r := by linarith
      have hden : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 = 1 := by linarith
      rw [hnum, hden, div_one]
    refine ⟨k₁, k₂, ?_, hk₂⟩
    rw [hk₁, hr_eq, mobiusTheta_periodic_int, mobiusTheta_mobiusPsi hr0 hr1]
  hΨ_inv_eq p hp hsph := by
    have hnorm : (p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2 + (p.ofLp 2) ^ 2 + (p.ofLp 3) ^ 2 = 1 := by
      have h1 : ‖p‖ = 1 := hsph
      have hsq : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      rw [h1] at hsq; linarith
    have hr_eq : rAmb2 p = 2 * (p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) - 1 := by
      unfold rAmb2; rw [hnorm, div_one]; linarith
    have hs1 : (1 + rAmb2 p) / 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 := by linarith
    have hs2 : (1 - rAmb2 p) / 2 = p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 := by linarith
    set z₁ : ℂ := ⟨p.ofLp 0, p.ofLp 1⟩
    set z₂ : ℂ := ⟨p.ofLp 2, p.ofLp 3⟩
    have hz₁_norm : ‖z₁‖ = Real.sqrt ((1 + rAmb2 p) / 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hs1]; congr 1; simp [z₁, sq]
    have hz₂_norm : ‖z₂‖ = Real.sqrt ((1 - rAmb2 p) / 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hs2]; congr 1; simp [z₂, sq]
    have hz₁_ne : z₁ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz₁_norm
      have : 0 < Real.sqrt ((1 + rAmb2 p) / 2) := Real.sqrt_pos.mpr (by linarith [hp.1])
      linarith
    have hz₂_ne : z₂ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hz₂_norm
      have : 0 < Real.sqrt ((1 - rAmb2 p) / 2) := Real.sqrt_pos.mpr (by linarith [hp.2.1])
      linarith
    unfold collarMap2
    rw [mobiusPsi_mobiusTheta hp.2.2.1 hp.2.2.2]
    ext i
    fin_cases i
    · change Real.sqrt ((1 + rAmb2 p) / 2) * Real.cos (Complex.arg z₁) = p.ofLp 0
      rw [← hz₁_norm, Complex.cos_arg hz₁_ne]
      exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₁_ne)
    · change Real.sqrt ((1 + rAmb2 p) / 2) * Real.sin (Complex.arg z₁) = p.ofLp 1
      rw [← hz₁_norm, Complex.sin_arg]
      exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₁_ne)
    · change Real.sqrt ((1 - rAmb2 p) / 2) * Real.cos (Complex.arg z₂) = p.ofLp 2
      rw [← hz₂_norm, Complex.cos_arg hz₂_ne]
      exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₂_ne)
    · change Real.sqrt ((1 - rAmb2 p) / 2) * Real.sin (Complex.arg z₂) = p.ofLp 3
      rw [← hz₂_norm, Complex.sin_arg]
      exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₂_ne)
  hambient_sub_range θ φ r hr0 hr1 v hv := by
    have hne_univ : unitSphere 4 ≠ Set.univ := by
      intro h
      have h0 : (0 : Euc 4) ∈ unitSphere 4 := h.symm ▸ Set.mem_univ _
      change ‖(0 : Euc 4)‖ = 1 at h0; norm_num at h0
    set p := collarMap2 θ φ r
    have horth : inner ℝ v p = 0 := by
      unfold ambientTangent at hv
      rw [ite_eq_right_iff.mpr fun h => (hne_univ h).elim] at hv
      have h1 := hv p (Submodule.subset_span (Set.mem_singleton p))
      rw [real_inner_comm] at h1; exact h1
    have hinner : v.ofLp 0 * p.ofLp 0 + v.ofLp 1 * p.ofLp 1 +
        v.ofLp 2 * p.ofLp 2 + v.ofLp 3 * p.ofLp 3 = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
      simp only [dotProduct, Fin.sum_univ_four, star_trivial] at horth
      linarith
    have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs1 : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = (1 + r) / 2 := by
      have h := hopfMap_hrVal (ψ := mobiusPsi θ r) (φ := φ) hr_abs
      unfold hrVal at h; dsimp only [p, collarMap2] at *; linarith
    have hs2 : p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 = (1 - r) / 2 := by
      have hsph : ‖p‖ = 1 := hopfMap_mem_sphere hr_abs
      have hsq : ‖p‖ ^ 2 = p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 + p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four]
      rw [hsph] at hsq; linarith
    have hp1_pos : 0 < (1 + r) / 2 := by linarith
    have hp2_pos : 0 < (1 - r) / 2 := by linarith
    have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
    have hpk_pos : 0 < poissonKernel (haVal r) (2 * θ) := by
      unfold poissonKernel
      exact div_pos (by nlinarith) (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ))
    set c_r : ℝ := 4 * (p.ofLp 0 * v.ofLp 0 + p.ofLp 1 * v.ofLp 1)
    set ψ' : ℝ := (p.ofLp 0 * v.ofLp 1 - p.ofLp 1 * v.ofLp 0) / ((1 + r) / 2)
    set b : ℝ := (p.ofLp 2 * v.ofLp 3 - p.ofLp 3 * v.ofLp 2) / ((1 - r) / 2)
    set a : ℝ := (ψ' - haDerivVal r * Real.sin (2 * mobiusPsi θ r) / (1 - (haVal r) ^ 2) * c_r) /
      poissonKernel (haVal r) (2 * θ)
    refine ⟨a, b, c_r, ?_⟩
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ q.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hcd_cm2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2)
        {q | 0 < q.2.2 ∧ q.2.2 < 1 / 4} := by
      have hpsi : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => mobiusPsi q.1 q.2.2) {q | 0 < q.2.2 ∧ q.2.2 < 1 / 4} :=
        mobiusPsi_contDiffOn.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
          fun q hq => ⟨Set.mem_univ _, hq.1, hq.2⟩
      exact hopfMap_contDiffOn.comp (hpsi.prodMk
        ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk (contDiff_snd.comp contDiff_snd).contDiffOn))
        fun q ⟨h1, h2⟩ => by change |q.2.2| < 1; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2) (θ, φ, r) :=
      (hcd_cm2.differentiableOn (by simp) _ ⟨hr0, hr1⟩).differentiableAt (hopen.mem_nhds ⟨hr0, hr1⟩)
    have hline1 : HasDerivAt (fun t : ℝ => θ + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add θ
    have hline2 : HasDerivAt (fun t : ℝ => φ + t * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add φ
    have hline3 : HasDerivAt (fun t : ℝ => r + t * c_r) c_r 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c_r).const_add r
    have hline : HasDerivAt (fun t : ℝ => (θ + t * a, φ + t * b, r + t * c_r)) (a, b, c_r) 0 :=
      hline1.prodMk (hline2.prodMk hline3)
    have hfd_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2) (θ, φ, r))
        (θ + 0 * a, φ + 0 * b, r + 0 * c_r) := by simpa using hdiff.hasFDerivAt
    have hd1 : HasDerivAt (fun t : ℝ => collarMap2 (θ + t * a) (φ + t * b) (r + t * c_r))
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2) (θ, φ, r) (a, b, c_r)) 0 := by
      simpa [Function.comp_def] using hfd_at.comp_hasDerivAt 0 hline
    have hd_psi := hasDerivAt_mobiusPsi_comp (θ := fun t => θ + t * a) (r := fun t => r + t * c_r) (t := 0)
      (by simpa using hr0) (by simpa using hr1) hline1 hline3
    have ⟨hd2, hC1, hC2, hC3⟩ := hasDerivAt_hopfMap
      (φ := fun t => φ + t * b) (by simpa using hr_abs) hd_psi hline2 hline3
    set w := fderiv ℝ (fun q : ℝ × ℝ × ℝ => collarMap2 q.1 q.2.1 q.2.2) (θ, φ, r) (a, b, c_r)
    have hw_eq := hd1.unique hd2
    simp only [zero_mul, add_zero] at hw_eq hC1 hC2 hC3
    have hpsi_val : poissonKernel (haVal r) (2 * θ) * a +
        haDerivVal r * Real.sin (2 * mobiusPsi θ r) / (1 - (haVal r) ^ 2) * c_r = ψ' := by
      dsimp only [a]; field_simp [hpk_pos.ne']; ring
    have hC1' : p.ofLp 0 * w.ofLp 1 - p.ofLp 1 * w.ofLp 0 = p.ofLp 0 * v.ofLp 1 - p.ofLp 1 * v.ofLp 0 := by
      rw [hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change (hopfMap (mobiusPsi θ r) φ r).ofLp 0 * _ - (hopfMap (mobiusPsi θ r) φ r).ofLp 1 * _ = _
      rw [hC1, hpsi_val]; dsimp only [ψ']; field_simp [hp1_pos.ne']
    have hC3' : 4 * (p.ofLp 0 * w.ofLp 0 + p.ofLp 1 * w.ofLp 1) = c_r := by
      rw [hw_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      change 4 * ((hopfMap (mobiusPsi θ r) φ r).ofLp 0 * _ + (hopfMap (mobiusPsi θ r) φ r).ofLp 1 * _) = c_r
      exact hC3
    have hC2' : p.ofLp 2 * w.ofLp 3 - p.ofLp 3 * w.ofLp 2 = p.ofLp 2 * v.ofLp 3 - p.ofLp 3 * v.ofLp 2 := by
      rw [hw_eq]
      simp only [Matrix.cons_val]
      change (hopfMap (mobiusPsi θ r) φ r).ofLp 2 * _ - (hopfMap (mobiusPsi θ r) φ r).ofLp 3 * _ = _
      rw [hC2]; dsimp only [b]; field_simp [hp2_pos.ne', show 1 - r ≠ 0 by linarith]
    have hC4' : 4 * (p.ofLp 2 * w.ofLp 2 + p.ofLp 3 * w.ofLp 3) = -c_r := by
      have hw2 : w.ofLp 2 = -c_r / (2 * (1 - r)) * p.ofLp 2 - b * p.ofLp 3 := by
        rw [hw_eq]; simp [p, collarMap2]
      have hw3 : w.ofLp 3 = -c_r / (2 * (1 - r)) * p.ofLp 3 + b * p.ofLp 2 := by
        rw [hw_eq]; simp [p, collarMap2]
      rw [hw2, hw3]
      calc 4 * (p.ofLp 2 * (-c_r / (2 * (1 - r)) * p.ofLp 2 - b * p.ofLp 3) +
              p.ofLp 3 * (-c_r / (2 * (1 - r)) * p.ofLp 3 + b * p.ofLp 2))
          = 4 * (-c_r / (2 * (1 - r))) * (p.ofLp 2 ^ 2 + p.ofLp 3 ^ 2) := by ring
        _ = 4 * (-c_r / (2 * (1 - r))) * ((1 - r) / 2) := by rw [hs2]
        _ = -c_r := by field_simp [show 1 - r ≠ 0 by linarith]; ring
    set Δ0 := v.ofLp 0 - w.ofLp 0; set Δ1 := v.ofLp 1 - w.ofLp 1
    set Δ2 := v.ofLp 2 - w.ofLp 2; set Δ3 := v.ofLp 3 - w.ofLp 3
    have e01a : p.ofLp 0 * Δ1 - p.ofLp 1 * Δ0 = 0 := by dsimp only [Δ0, Δ1]; linarith
    have e01b : p.ofLp 0 * Δ0 + p.ofLp 1 * Δ1 = 0 := by dsimp only [Δ0, Δ1, c_r] at *; linarith
    have e23a : p.ofLp 2 * Δ3 - p.ofLp 3 * Δ2 = 0 := by dsimp only [Δ2, Δ3]; linarith
    have e23b : p.ofLp 2 * Δ2 + p.ofLp 3 * Δ3 = 0 := by dsimp only [Δ2, Δ3, c_r] at *; linarith
    have hΔ0 : Δ0 = 0 := (mul_eq_zero.mp (by rw [← hs1]; linear_combination p.ofLp 0 * e01b - p.ofLp 1 * e01a)).resolve_left hp1_pos.ne'
    have hΔ1 : Δ1 = 0 := (mul_eq_zero.mp (by rw [← hs1]; linear_combination p.ofLp 1 * e01b + p.ofLp 0 * e01a)).resolve_left hp1_pos.ne'
    have hΔ2 : Δ2 = 0 := (mul_eq_zero.mp (by rw [← hs2]; linear_combination p.ofLp 2 * e23b - p.ofLp 3 * e23a)).resolve_left hp2_pos.ne'
    have hΔ3 : Δ3 = 0 := (mul_eq_zero.mp (by rw [← hs2]; linear_combination p.ofLp 3 * e23b + p.ofLp 2 * e23a)).resolve_left hp2_pos.ne'
    ext i; fin_cases i
    · exact sub_eq_zero.mp hΔ0
    · exact sub_eq_zero.mp hΔ1
    · exact sub_eq_zero.mp hΔ2
    · exact sub_eq_zero.mp hΔ3
  W_speed _ _ r := (hbVal r) ^ 2 * r
  hW_smooth := by
    have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (hbVal p.2.2) ^ 2 * p.2.2) := by
      unfold hbVal; fun_prop
    exact hcd.contDiffOn
  hW_per _ _ _ := ⟨rfl, rfl⟩
  hW_pos _ _ _ hr0 hr1 := hbVal_sq_mul_r_pos hr0 hr1
  F_φ _ _ r := 1 / r + r ^ 119 / (hbVal r) ^ 2
  F_r θ φ r := collarDrift2 θ φ r c
  hode hr0 hr1 hθ hφ hrd := hopfPolyField_collar_ode hr0 hr1 hθ hφ hrd
  mkTorus := collarTorus2
  hmkTorus_param _ _ _ _ _ := rfl

/-! ### 3. `SuspensionData` and averaged coordinate inversion `W_avg_inv` -/

/-- Complete data for suspending a `C^∞` invariant graph `h` with Diophantine circle conjugacy `H`
of the `2π`-return map of an averaged `θ`-time ODE inside a `CollarChart n M`. -/
structure SuspensionData {n : ℕ} {M : Set (Euc n)} (chart : CollarChart n M) where
  N : ℕ
  s_lo : ℝ
  s_hi : ℝ
  s₁ : ℝ
  s₂ : ℝ
  δ_s : ℝ
  hs_lo_lt : s_lo < s₁
  hs₁_lt : s₁ < s₂
  hs₂_lt : s₂ < s_hi
  hδ_s_nn : 0 ≤ δ_s
  hs_lo_δ : s_lo + δ_s < s₁
  hs_hi_δ : s₂ < s_hi - δ_s
  h2N_pos : 0 < 2 * (N : ℝ) + s_lo
  h2N_small : 1 / (2 * (N : ℝ) + s_lo) < 1 / 4
  /-- Averaged `θ`-time ODE vector field `(V_x, V_s)` on `ℝ × ℝ × Ioo s_lo s_hi`. -/
  V_x : ℝ → ℝ → ℝ → ℝ
  V_s : ℝ → ℝ → ℝ → ℝ
  hVx_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_x p.1 p.2.1 p.2.2) {p | p.2.2 ∈ Ioo s_lo s_hi}
  hVs_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_s p.1 p.2.1 p.2.2) {p | p.2.2 ∈ Ioo s_lo s_hi}
  hV_per : ∀ θ x s, s ∈ Ioo s_lo s_hi →
    V_x (θ + 2 * Real.pi) x s = V_x θ x s ∧ V_x θ (x + 2 * Real.pi) s = V_x θ x s ∧
    V_s (θ + 2 * Real.pi) x s = V_s θ x s ∧ V_s θ (x + 2 * Real.pi) s = V_s θ x s
  /-- Flow `(x_sol θ x₀ s₀, s_sol θ x₀ s₀)` of `(V_x, V_s)` starting from `(x₀, s₀)` at `θ = 0`,
  defined and smooth on `|θ| < 3π` (and staying in `Ioo s_lo s_hi` for `|θ| ≤ 3π`, `s₀ ∈ Icc s₁ s₂`). -/
  x_sol : ℝ → ℝ → ℝ → ℝ
  s_sol : ℝ → ℝ → ℝ → ℝ
  hx_sol_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => x_sol p.1 p.2.1 p.2.2)
    {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi}
  hs_sol_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_sol p.1 p.2.1 p.2.2)
    {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi}
  hsol_zero : ∀ x₀ s₀, s₀ ∈ Ioo s_lo s_hi → x_sol 0 x₀ s₀ = x₀ ∧ s_sol 0 x₀ s₀ = s₀
  hsol_mem : ∀ θ x₀ s₀, |θ| ≤ 3 * Real.pi → s₀ ∈ Icc s₁ s₂ → s_sol θ x₀ s₀ ∈ Ioo s_lo s_hi
  hsol_mem_inner : ∀ θ x₀ s₀, |θ| ≤ 3 * Real.pi → s₀ ∈ Icc s₁ s₂ → s_sol θ x₀ s₀ ∈ Ioo (s_lo + δ_s) (s_hi - δ_s)
  hsol_ode : ∀ x₀ s₀, s₀ ∈ Icc s₁ s₂ → ∀ θ : ℝ, |θ| ≤ 3 * Real.pi →
    HasDerivAt (fun τ => x_sol τ x₀ s₀) (V_x θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ ∧
    HasDerivAt (fun τ => s_sol τ x₀ s₀) (V_s θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ
  hsol_equiv : ∀ θ x₀ s₀, |θ| ≤ 3 * Real.pi → s₀ ∈ Icc s₁ s₂ →
    x_sol θ (x₀ + 2 * Real.pi) s₀ = x_sol θ x₀ s₀ + 2 * Real.pi ∧
    s_sol θ (x₀ + 2 * Real.pi) s₀ = s_sol θ x₀ s₀
  /-- `C^∞` averaging coordinate change `W_avg(θ, x, s) = (x + Δφ(θ, x, s), s + Δs(θ, x, s))`. -/
  Δφ : ℝ → ℝ → ℝ → ℝ
  Δs : ℝ → ℝ → ℝ → ℝ
  hΔφ_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Δφ p.1 p.2.1 p.2.2) {p | p.2.2 ∈ Ioo s_lo s_hi}
  hΔs_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Δs p.1 p.2.1 p.2.2) {p | p.2.2 ∈ Ioo s_lo s_hi}
  hΔ_per : ∀ θ x s, s ∈ Ioo s_lo s_hi →
    Δφ (θ + 2 * Real.pi) x s = Δφ θ x s ∧ Δφ θ (x + 2 * Real.pi) s = Δφ θ x s ∧
    Δs (θ + 2 * Real.pi) x s = Δs θ x s ∧ Δs θ (x + 2 * Real.pi) s = Δs θ x s
  hΔ_lip : ∀ θ x₁ s₁' x₂ s₂', s₁' ∈ Icc s₁ s₂ → s₂' ∈ Icc s₁ s₂ →
    |Δφ θ x₁ s₁' - Δφ θ x₂ s₂'| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|) ∧
    |Δs θ x₁ s₁' - Δs θ x₂ s₂'| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|)
  hΔs_bd : ∀ θ x s, s ∈ Ioo s_lo s_hi → |Δs θ x s| ≤ δ_s
  /-- Exact ODE pushforward from `(V_x, V_s)` to `(chart.F_φ, chart.F_r)` via `W_avg` and `r = 1/(2N + s')`. -/
  hpush_ode : ∀ {x s : ℝ → ℝ} {θ : ℝ}, s θ ∈ Ioo s_lo s_hi →
    HasDerivAt x (V_x θ (x θ) (s θ)) θ →
    HasDerivAt s (V_s θ (x θ) (s θ)) θ →
    let φ := fun τ => x τ + Δφ τ (x τ) (s τ)
    let r := fun τ => 1 / (2 * (N : ℝ) + s τ + Δs τ (x τ) (s τ))
    HasDerivAt φ (chart.F_φ θ (φ θ) (r θ)) θ ∧ HasDerivAt r (chart.F_r θ (φ θ) (r θ)) θ
  /-- `C^∞` `1`-periodic invariant graph `h` of the `2π`-return map `(X, S)`. -/
  h : ℝ → ℝ
  hh_smooth : ContDiff ℝ ∞ h
  hh_per : ∀ u, h (u + 1) = h u
  hh_mem : ∀ u, h u ∈ Ioo s₁ s₂
  hh_slice_mem : ∀ θ u, |θ| ≤ 3 * Real.pi → s_sol θ (2 * Real.pi * u) (h u) ∈ Ioo (s₁ + 2 * δ_s) (s₂ - 2 * δ_s)
  hh_inv : ∀ u, s_sol (2 * Real.pi) (2 * Real.pi * u) (h u) =
    h (x_sol (2 * Real.pi) (2 * Real.pi * u) (h u) / (2 * Real.pi))
  hφ_graph_mono : ∀ θ u, |θ| ≤ 3 * Real.pi → 0 < deriv (fun w =>
    x_sol θ (2 * Real.pi * w) (h w) +
      Δφ θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w))) u
  /-- `C^∞` Diophantine circle conjugacy `H` for `u ↦ X(u, h u)`. -/
  α : ℝ
  M₀ : ℝ
  hM₀ : 1 ≤ M₀
  hdioph : IsDioph1D M₀ α
  H : ℝ → ℝ
  hH_smooth : ContDiff ℝ ∞ H
  hH_equiv : ∀ u, H (u + 1) = H u + 1
  hH_deriv_pos : ∀ u, 0 < deriv H u
  hH_conj : ∀ u, H (u + α) = x_sol (2 * Real.pi) (2 * Real.pi * H u) (h (H u)) / (2 * Real.pi)

namespace SuspensionData

variable {n : ℕ} {M : Set (Euc n)} {chart : CollarChart n M} (D : SuspensionData chart)

lemma hΔs_in_ioo {θ x s : ℝ} (hs : s ∈ Ioo (D.s_lo + D.δ_s) (D.s_hi - D.δ_s)) :
    s + D.Δs θ x s ∈ Ioo D.s_lo D.s_hi := by
  have hs0 : s ∈ Ioo D.s_lo D.s_hi :=
    ⟨by linarith [hs.1, D.hδ_s_nn], by linarith [hs.2, D.hδ_s_nn]⟩
  have hbd := abs_le.mp (D.hΔs_bd θ x s hs0)
  exact ⟨by linarith [hs.1, hbd.1], by linarith [hs.2, hbd.2]⟩

/-- Collar angle on the invariant torus as a function of `(θ, u)`. -/
noncomputable def φ_graph (θ u : ℝ) : ℝ :=
  D.x_sol θ (2 * Real.pi * u) (D.h u) +
    D.Δφ θ (D.x_sol θ (2 * Real.pi * u) (D.h u)) (D.s_sol θ (2 * Real.pi * u) (D.h u))

/-- Collar radius on the invariant torus as a function of `(θ, u)`. -/
noncomputable def r_graph (θ u : ℝ) : ℝ :=
  1 / (2 * (D.N : ℝ) + D.s_sol θ (2 * Real.pi * u) (D.h u) +
    D.Δs θ (D.x_sol θ (2 * Real.pi * u) (D.h u)) (D.s_sol θ (2 * Real.pi * u) (D.h u)))

/-- Full collar angle `(θ, u, s) ↦ φ` for any strip point `(u, s)`. -/
noncomputable def φ_full (θ u s : ℝ) : ℝ :=
  D.x_sol θ (2 * Real.pi * u) s +
    D.Δφ θ (D.x_sol θ (2 * Real.pi * u) s) (D.s_sol θ (2 * Real.pi * u) s)

/-- Full collar radius `(θ, u, s) ↦ r` for any strip point `(u, s)`. -/
noncomputable def r_full (θ u s : ℝ) : ℝ :=
  1 / (2 * (D.N : ℝ) + D.s_sol θ (2 * Real.pi * u) s +
    D.Δs θ (D.x_sol θ (2 * Real.pi * u) s) (D.s_sol θ (2 * Real.pi * u) s))

/-- Return map `X(u, s)` in period-1 coordinates. -/
noncomputable def X_ret (u s : ℝ) : ℝ :=
  D.x_sol (2 * Real.pi) (2 * Real.pi * u) s / (2 * Real.pi)

/-- Return map `S(u, s)`. -/
noncomputable def S_ret (u s : ℝ) : ℝ :=
  D.s_sol (2 * Real.pi) (2 * Real.pi * u) s

/-- Backward return map `X_bwd(u, s)` in period-1 coordinates. -/
noncomputable def X_bwd (u s : ℝ) : ℝ :=
  D.x_sol (-(2 * Real.pi)) (2 * Real.pi * u) s / (2 * Real.pi)

/-- Backward return map `S_bwd(u, s)`. -/
noncomputable def S_bwd (u s : ℝ) : ℝ :=
  D.s_sol (-(2 * Real.pi)) (2 * Real.pi * u) s

lemma r_of_s_bounds {s' : ℝ} (hs' : s' ∈ Ioo D.s_lo D.s_hi) :
    1 / (2 * (D.N : ℝ) + D.s_hi) < 1 / (2 * (D.N : ℝ) + s') ∧
    1 / (2 * (D.N : ℝ) + s') < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
    0 < 1 / (2 * (D.N : ℝ) + s') ∧ 1 / (2 * (D.N : ℝ) + s') < 1 / 4 := by
  have h1 : 0 < 2 * (D.N : ℝ) + s' := by linarith [D.h2N_pos, hs'.1]
  have h2 : 0 < 2 * (D.N : ℝ) + D.s_hi := by linarith [D.h2N_pos, D.hs_lo_lt, D.hs₁_lt, D.hs₂_lt]
  have hlo : 1 / (2 * (D.N : ℝ) + D.s_hi) < 1 / (2 * (D.N : ℝ) + s') :=
    one_div_lt_one_div_of_lt h1 (by linarith [hs'.2])
  have hhi : 1 / (2 * (D.N : ℝ) + s') < 1 / (2 * (D.N : ℝ) + D.s_lo) :=
    one_div_lt_one_div_of_lt D.h2N_pos (by linarith [hs'.1])
  exact ⟨hlo, hhi, by positivity, lt_trans hhi D.h2N_small⟩

lemma r_full_bounds {θ u s : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (hs : s ∈ Icc D.s₁ D.s₂) :
    1 / (2 * (D.N : ℝ) + D.s_hi) < D.r_full θ u s ∧
    D.r_full θ u s < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
    0 < D.r_full θ u s ∧ D.r_full θ u s < 1 / 4 := by
  have hs_mem := D.hsol_mem_inner θ (2 * Real.pi * u) s hθ hs
  have hs'_mem := D.hΔs_in_ioo (θ := θ) (x := D.x_sol θ (2 * Real.pi * u) s) hs_mem
  unfold r_full
  rw [add_assoc]
  exact D.r_of_s_bounds hs'_mem

lemma r_graph_bounds {θ : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (u : ℝ) :
    1 / (2 * (D.N : ℝ) + D.s_hi) < D.r_graph θ u ∧
    D.r_graph θ u < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
    0 < D.r_graph θ u ∧ D.r_graph θ u < 1 / 4 :=
  D.r_full_bounds hθ (Ioo_subset_Icc_self (D.hh_mem u))

/-- `2π`-shift law of the `2π`-periodic ODE `(V_x, V_s)`: shifting initial time by `±2π`
matches composing with the `(±2π)`-return map whenever both `θ` and `θ + 2π k` lie in `[-3π, 3π]`. -/
lemma hsol_shift_two_pi {x₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc D.s₁ D.s₂)
    {k : ℤ} (hk : k = 1 ∨ k = -1)
    (hret_mem : D.s_sol (2 * Real.pi * (k : ℝ)) x₀ s₀ ∈ Icc D.s₁ D.s₂)
    {θ : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (hθk : |θ + 2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi) :
    D.x_sol (θ + 2 * Real.pi * (k : ℝ)) x₀ s₀ =
      D.x_sol θ (D.x_sol (2 * Real.pi * (k : ℝ)) x₀ s₀) (D.s_sol (2 * Real.pi * (k : ℝ)) x₀ s₀) ∧
    D.s_sol (θ + 2 * Real.pi * (k : ℝ)) x₀ s₀ =
      D.s_sol θ (D.x_sol (2 * Real.pi * (k : ℝ)) x₀ s₀) (D.s_sol (2 * Real.pi * (k : ℝ)) x₀ s₀) := by
  let W : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo D.s_lo D.s_hi}
  have hW_open : IsOpen W := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  let V_aug : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1, D.V_x p.1 p.2.1 p.2.2, D.V_s p.1 p.2.1 p.2.2)
  have hV_cd : ContDiffOn ℝ 1 V_aug W :=
    (contDiffOn_const.prodMk ((D.hVx_smooth.of_le (by simp)).prodMk (D.hVs_smooth.of_le (by simp))))
  let x₁ := D.x_sol (2 * Real.pi * (k : ℝ)) x₀ s₀
  let s₁' := D.s_sol (2 * Real.pi * (k : ℝ)) x₀ s₀
  let γ₁ : ℝ → ℝ × ℝ × ℝ := fun τ => (τ, D.x_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀,
    D.s_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)
  let γ₂ : ℝ → ℝ × ℝ × ℝ := fun τ => (τ, D.x_sol τ x₁ s₁', D.s_sol τ x₁ s₁')
  have h2pik_le : |2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi := by
    rcases hk with rfl | rfl
    · simp only [Int.cast_one, mul_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_pos]
    · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_pos]
  have hτ_bds : ∀ τ ∈ Icc (min 0 θ) (max 0 θ),
      |τ| ≤ 3 * Real.pi ∧ |τ + 2 * Real.pi * (k : ℝ)| ≤ 3 * Real.pi := by
    intro τ hτ
    have hθ_ab := abs_le.mp hθ
    have hθk_ab := abs_le.mp hθk
    have h2_ab := abs_le.mp h2pik_le
    rcases le_total 0 θ with h0θ | hθ0
    · rw [min_eq_left h0θ, max_eq_right h0θ] at hτ
      exact ⟨abs_le.mpr ⟨by linarith [hτ.1, hθ_ab.1], by linarith [hτ.2, hθ_ab.2]⟩,
             abs_le.mpr ⟨by linarith [hτ.1, h2_ab.1], by linarith [hτ.2, hθk_ab.2]⟩⟩
    · rw [min_eq_right hθ0, max_eq_left hθ0] at hτ
      exact ⟨abs_le.mpr ⟨by linarith [hτ.1, hθ_ab.1], by linarith [hτ.2, hθ_ab.2]⟩,
             abs_le.mpr ⟨by linarith [hτ.1, hθk_ab.1], by linarith [hτ.2, h2_ab.2]⟩⟩
  have hV_shift : ∀ τ x s, s ∈ Ioo D.s_lo D.s_hi →
      D.V_x (τ + 2 * Real.pi * (k : ℝ)) x s = D.V_x τ x s ∧
      D.V_s (τ + 2 * Real.pi * (k : ℝ)) x s = D.V_s τ x s := by
    intro τ x s hs
    rcases hk with rfl | rfl
    · simp only [Int.cast_one, mul_one]
      exact ⟨(D.hV_per τ x s hs).1, (D.hV_per τ x s hs).2.2.1⟩
    · simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]
      have h1 := D.hV_per (τ - 2 * Real.pi) x s hs
      rw [sub_add_cancel] at h1
      exact ⟨h1.1.symm, h1.2.2.1.symm⟩
  have h1_ode : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), HasDerivAt γ₁ (V_aug (γ₁ τ)) τ := by
    intro τ hτ
    have hbd := (hτ_bds τ hτ).2
    have hsh : HasDerivAt (fun u : ℝ => u + 2 * Real.pi * (k : ℝ)) 1 τ := by
      simpa using (hasDerivAt_id τ).add_const (2 * Real.pi * (k : ℝ))
    have ⟨hdx, hds⟩ := D.hsol_ode x₀ s₀ hs₀ (τ + 2 * Real.pi * (k : ℝ)) hbd
    have hdx' : HasDerivAt (fun u => D.x_sol (u + 2 * Real.pi * (k : ℝ)) x₀ s₀)
        (D.V_x τ (D.x_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)
          (D.s_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)) τ := by
      have hc := hdx.scomp τ hsh
      have hvs := (hV_shift τ (D.x_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)
        (D.s_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀) (D.hsol_mem (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀ hbd hs₀)).1
      simpa [Function.comp_def, hvs] using hc
    have hds' : HasDerivAt (fun u => D.s_sol (u + 2 * Real.pi * (k : ℝ)) x₀ s₀)
        (D.V_s τ (D.x_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)
          (D.s_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)) τ := by
      have hc := hds.scomp τ hsh
      have hvs := (hV_shift τ (D.x_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀)
        (D.s_sol (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀) (D.hsol_mem (τ + 2 * Real.pi * (k : ℝ)) x₀ s₀ hbd hs₀)).2
      simpa [Function.comp_def, hvs] using hc
    exact (hasDerivAt_id τ).prodMk (hdx'.prodMk hds')
  have h2_ode : ∀ τ ∈ Icc (min 0 θ) (max 0 θ), HasDerivAt γ₂ (V_aug (γ₂ τ)) τ := by
    intro τ hτ
    have ⟨hdx, hds⟩ := D.hsol_ode x₁ s₁' hret_mem τ (hτ_bds τ hτ).1
    exact (hasDerivAt_id τ).prodMk (hdx.prodMk hds)
  have h0 : γ₁ 0 = γ₂ 0 := by
    have ⟨hx0, hs0⟩ := D.hsol_zero x₁ s₁' ⟨lt_of_lt_of_le D.hs_lo_lt hret_mem.1,
      lt_of_le_of_lt hret_mem.2 D.hs₂_lt⟩
    simp [γ₁, γ₂, x₁, s₁', hx0, hs0]
  have heq := ode_unique_Icc_of_mem hW_open hV_cd (t₀ := 0) ⟨min_le_left _ _, le_max_left _ _⟩
    (fun τ hτ => D.hsol_mem _ x₀ s₀ (hτ_bds τ hτ).2 hs₀)
    (fun τ hτ => D.hsol_mem _ x₁ s₁' (hτ_bds τ hτ).1 hret_mem)
    h1_ode h2_ode h0 θ ⟨min_le_right _ _, le_max_right _ _⟩
  exact ⟨congrArg (fun p => p.2.1) heq, congrArg (fun p => p.2.2) heq⟩

lemma hsol_equiv_int {θ x₀ s₀ : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (hs₀ : s₀ ∈ Icc D.s₁ D.s₂) (k : ℤ) :
    D.x_sol θ (x₀ + 2 * Real.pi * (k : ℝ)) s₀ = D.x_sol θ x₀ s₀ + 2 * Real.pi * (k : ℝ) ∧
    D.s_sol θ (x₀ + 2 * Real.pi * (k : ℝ)) s₀ = D.s_sol θ x₀ s₀ := by
  have hsub : ∀ y : ℝ, D.x_sol θ (y - 2 * Real.pi) s₀ = D.x_sol θ y s₀ - 2 * Real.pi ∧
      D.s_sol θ (y - 2 * Real.pi) s₀ = D.s_sol θ y s₀ := fun y => by
    have h := D.hsol_equiv θ (y - 2 * Real.pi) s₀ hθ hs₀
    rw [sub_add_cancel] at h
    exact ⟨by linarith [h.1], h.2.symm⟩
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      have harg : x₀ + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ) =
          (x₀ + 2 * Real.pi * ((m : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
      rw [harg, (D.hsol_equiv _ _ s₀ hθ hs₀).1, (D.hsol_equiv _ _ s₀ hθ hs₀).2, ih.1, ih.2]
      exact ⟨by push_cast; ring, rfl⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      have harg : x₀ + 2 * Real.pi * ((-(m + 1 : ℕ) : ℤ) : ℝ) =
          (x₀ + 2 * Real.pi * ((-(m : ℕ) : ℤ) : ℝ)) - 2 * Real.pi := by push_cast; ring
      rw [harg, (hsub _).1, (hsub _).2, ih.1, ih.2]
      exact ⟨by push_cast; ring, rfl⟩

lemma φ_graph_r_graph_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.φ_graph p.1 p.2) {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)} ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.r_graph p.1 p.2) {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)} := by
  let S_θ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)}
  have htrip : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1, 2 * Real.pi * p.2, D.h p.2)) S_θ :=
    (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).prodMk (D.hh_smooth.comp contDiff_snd))).contDiffOn
  have hmem : ∀ p ∈ S_θ, (p.1, 2 * Real.pi * p.2, D.h p.2) ∈
      {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ q.2.2 ∈ Ioo D.s_lo D.s_hi} :=
    fun p hp => ⟨hp, ⟨lt_trans D.hs_lo_lt (D.hh_mem p.2).1, lt_trans (D.hh_mem p.2).2 D.hs₂_lt⟩⟩
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.x_sol p.1 (2 * Real.pi * p.2) (D.h p.2)) S_θ :=
    D.hx_sol_smooth.comp htrip hmem
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.s_sol p.1 (2 * Real.pi * p.2) (D.h p.2)) S_θ :=
    D.hs_sol_smooth.comp htrip hmem
  have hmem2 : ∀ p ∈ S_θ, (p.1, D.x_sol p.1 (2 * Real.pi * p.2) (D.h p.2),
      D.s_sol p.1 (2 * Real.pi * p.2) (D.h p.2)) ∈ {q : ℝ × ℝ × ℝ | q.2.2 ∈ Ioo D.s_lo D.s_hi} :=
    fun p hp => D.hsol_mem p.1 (2 * Real.pi * p.2) (D.h p.2)
      (abs_le.mpr ⟨hp.1.le, hp.2.le⟩) (Ioo_subset_Icc_self (D.hh_mem p.2))
  have hΔφ_cd := D.hΔφ_smooth.comp (contDiffOn_fst.prodMk (hx.prodMk hs)) hmem2
  have hΔs_cd := D.hΔs_smooth.comp (contDiffOn_fst.prodMk (hx.prodMk hs)) hmem2
  refine ⟨hx.add hΔφ_cd, (contDiffOn_const (c := (1 : ℝ))).div
    (((contDiffOn_const (c := 2 * (D.N : ℝ))).add hs).add hΔs_cd) fun p hp => ?_⟩
  have h1 := (D.hΔs_in_ioo (θ := p.1) (x := D.x_sol p.1 (2 * Real.pi * p.2) (D.h p.2))
    (D.hsol_mem_inner p.1 (2 * Real.pi * p.2) (D.h p.2)
      (abs_le.mpr ⟨hp.1.le, hp.2.le⟩) (Ioo_subset_Icc_self (D.hh_mem p.2)))).1
  linarith [D.h2N_pos]

lemma φ_graph_r_graph_equiv_u {θ : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (u : ℝ) :
    D.φ_graph θ (u + 1) = D.φ_graph θ u + 2 * Real.pi ∧
    D.r_graph θ (u + 1) = D.r_graph θ u := by
  have hm := Ioo_subset_Icc_self (D.hh_mem u)
  have harg : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
  have ⟨hx, hs⟩ := D.hsol_equiv θ (2 * Real.pi * u) (D.h u) hθ hm
  have hs_mem := D.hsol_mem θ (2 * Real.pi * u) (D.h u) hθ hm
  have hΔ := D.hΔ_per θ (D.x_sol θ (2 * Real.pi * u) (D.h u)) (D.s_sol θ (2 * Real.pi * u) (D.h u)) hs_mem
  unfold φ_graph r_graph
  rw [D.hh_per u, harg, hx, hs, hΔ.2.1, hΔ.2.2.2]
  exact ⟨by ring, rfl⟩

lemma φ_graph_r_graph_shift_θ {θ : ℝ} (hθ : |θ| ≤ 3 * Real.pi) (hθ2 : |θ + 2 * Real.pi| ≤ 3 * Real.pi) (u : ℝ) :
    D.φ_graph (θ + 2 * Real.pi) u = D.φ_graph θ (D.X_ret u (D.h u)) ∧
    D.r_graph (θ + 2 * Real.pi) u = D.r_graph θ (D.X_ret u (D.h u)) := by
  have hm := Ioo_subset_Icc_self (D.hh_mem u)
  have hret_mem : D.s_sol (2 * Real.pi * (1 : ℤ)) (2 * Real.pi * u) (D.h u) ∈ Icc D.s₁ D.s₂ := by
    simp only [Int.cast_one, mul_one]
    rw [D.hh_inv u]
    exact Ioo_subset_Icc_self (D.hh_mem _)
  have ⟨hx, hs⟩ := D.hsol_shift_two_pi hm (Or.inl rfl) hret_mem hθ (by simpa using hθ2)
  simp only [Int.cast_one, mul_one] at hx hs
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  have hX_eq : 2 * Real.pi * D.X_ret u (D.h u) = D.x_sol (2 * Real.pi) (2 * Real.pi * u) (D.h u) := by
    unfold X_ret; exact mul_div_cancel₀ _ h2pi_ne
  have hS_eq : D.h (D.X_ret u (D.h u)) = D.s_sol (2 * Real.pi) (2 * Real.pi * u) (D.h u) :=
    (D.hh_inv u).symm
  rw [← hX_eq, ← hS_eq] at hx hs
  have hs_mem := D.hsol_mem θ (2 * Real.pi * D.X_ret u (D.h u)) (D.h (D.X_ret u (D.h u)))
    hθ (Ioo_subset_Icc_self (D.hh_mem _))
  have hΔ := D.hΔ_per θ (D.x_sol θ (2 * Real.pi * D.X_ret u (D.h u)) (D.h (D.X_ret u (D.h u))))
    (D.s_sol θ (2 * Real.pi * D.X_ret u (D.h u)) (D.h (D.X_ret u (D.h u)))) hs_mem
  unfold φ_graph r_graph
  rw [hx, hs, hΔ.1, hΔ.2.2.1]
  exact ⟨rfl, rfl⟩

/-- `W_avg(θ, ·, ·)` inversion on `ℝ × Icc (s₁ + δ_s) (s₂ - δ_s)` via Banach fixed point. -/
private lemma existsUnique_W_avg_inv (θ φ s' : ℝ) (hs' : s' ∈ Icc (D.s₁ + D.δ_s) (D.s₂ - D.δ_s)) :
    ∃! p : ℝ × Icc D.s₁ D.s₂,
      p.1 + D.Δφ θ p.1 p.2.1 = φ ∧ p.2.1 + D.Δs θ p.1 p.2.1 = s' := by
  have : Nonempty (Icc D.s₁ D.s₂) := ⟨⟨D.s₁, left_mem_Icc.mpr D.hs₁_lt.le⟩⟩
  have : CompleteSpace (Icc D.s₁ D.s₂) := isClosed_Icc.completeSpace_coe
  let F : ℝ × Icc D.s₁ D.s₂ → ℝ × Icc D.s₁ D.s₂ := fun p =>
    (φ - D.Δφ θ p.1 p.2.1,
     ⟨s' - D.Δs θ p.1 p.2.1, by
       have hmem : p.2.1 ∈ Ioo D.s_lo D.s_hi :=
         ⟨lt_of_lt_of_le D.hs_lo_lt p.2.2.1, lt_of_le_of_lt p.2.2.2 D.hs₂_lt⟩
       have hbd := abs_le.mp (D.hΔs_bd θ p.1 p.2.1 hmem)
       exact ⟨by linarith [hs'.1, hbd.2], by linarith [hs'.2, hbd.1]⟩⟩)
  have hcontr : ContractingWith (1 / 2 : NNReal) F := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have ⟨h1, h2⟩ := D.hΔ_lip θ p.1 p.2.1 q.1 q.2.1 p.2.2 q.2.2
    rw [Prod.dist_eq, max_le_iff]
    have hd1 : |p.1 - q.1| ≤ dist p q := by
      rw [Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |p.2.1 - q.2.1| ≤ dist p q := by
      rw [Prod.dist_eq]; exact le_max_right _ _
    constructor
    · change |φ - D.Δφ θ p.1 p.2.1 - (φ - D.Δφ θ q.1 q.2.1)| ≤ _
      rw [show φ - D.Δφ θ p.1 p.2.1 - (φ - D.Δφ θ q.1 q.2.1) = -(D.Δφ θ p.1 p.2.1 - D.Δφ θ q.1 q.2.1) by ring,
        abs_neg]
      have hcast : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [hcast]; linarith
    · change |s' - D.Δs θ p.1 p.2.1 - (s' - D.Δs θ q.1 q.2.1)| ≤ _
      rw [show s' - D.Δs θ p.1 p.2.1 - (s' - D.Δs θ q.1 q.2.1) = -(D.Δs θ p.1 p.2.1 - D.Δs θ q.1 q.2.1) by ring,
        abs_neg]
      have hcast : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
      rw [hcast]; linarith
  let p₀ : ℝ × Icc D.s₁ D.s₂ := (0, ⟨D.s₁, left_mem_Icc.mpr D.hs₁_lt.le⟩)
  refine ⟨hcontr.fixedPoint F, ?_, ?_⟩
  · have hfix := hcontr.fixedPoint_isFixedPt (f := F)
    have h1 := congrArg Prod.fst hfix
    have h2 := congrArg (fun q : ℝ × Icc D.s₁ D.s₂ => q.2.1) hfix
    dsimp only [F] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro q ⟨hq1, hq2⟩
    have hfix : Function.IsFixedPt F q := by
      ext
      · change φ - D.Δφ θ q.1 q.2.1 = q.1; linarith
      · change s' - D.Δs θ q.1 q.2.1 = q.2.1; linarith
    exact hcontr.fixedPoint_unique hfix

/-! ### 4. Radial graph `collarGraphR` and embedded torus `collarTorus` -/

lemma φ_graph_bijective {θ : ℝ} (hθ : |θ| < 3 * Real.pi) :
    StrictMono (fun u => D.φ_graph θ u) ∧ Function.Surjective (fun u => D.φ_graph θ u) := by
  have hmono : StrictMono (fun u => D.φ_graph θ u) :=
    strictMono_of_deriv_pos fun u => D.hφ_graph_mono θ u hθ.le
  have hcont : Continuous (fun u => D.φ_graph θ u) :=
    D.φ_graph_r_graph_smooth.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ => abs_lt.mp hθ
  have hequiv : ∀ (u : ℝ) (k : ℤ), D.φ_graph θ (u + (k : ℝ)) = D.φ_graph θ u + 2 * Real.pi * (k : ℝ) := by
    intro u k
    have hsub : ∀ y : ℝ, D.φ_graph θ (y - 1) = D.φ_graph θ y - 2 * Real.pi := fun y => by
      have := (D.φ_graph_r_graph_equiv_u hθ.le (y - 1)).1; rw [sub_add_cancel] at this; linarith
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show u + (((m + 1 : ℕ) : ℤ) : ℝ) = (u + ((m : ℤ) : ℝ)) + 1 by push_cast; ring,
          (D.φ_graph_r_graph_equiv_u hθ.le _).1, ih]; push_cast; ring
    · induction m with
      | zero => simp
      | succ m ih =>
        rw [show u + ((-(m + 1 : ℕ) : ℤ) : ℝ) = (u + ((-(m : ℕ) : ℤ) : ℝ)) - 1 by push_cast; ring,
          hsub, ih]; push_cast; ring
  have hsurj : Function.Surjective (fun u => D.φ_graph θ u) := by
    intro φ
    obtain ⟨M, hM⟩ := exists_nat_gt ((|φ - D.φ_graph θ 0| + 1) / (2 * Real.pi))
    have hM_mul : |φ - D.φ_graph θ 0| + 1 < 2 * Real.pi * (M : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hM; linarith
    have hlo : D.φ_graph θ (-(M : ℝ)) ≤ φ := by
      have h1 := hequiv 0 (-(M : ℤ))
      simp only [zero_add, Int.cast_neg, Int.cast_natCast, mul_neg] at h1
      rw [h1]; linarith [(abs_le.mp (le_refl |φ - D.φ_graph θ 0|)).1]
    have hhi : φ ≤ D.φ_graph θ (M : ℝ) := by
      have h1 := hequiv 0 (M : ℤ)
      simp only [zero_add, Int.cast_natCast] at h1
      rw [h1]; linarith [(abs_le.mp (le_refl |φ - D.φ_graph θ 0|)).2]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc
      (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ))
      hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  exact ⟨hmono, hsurj⟩

/-- Smooth local inverse `u_inv(θ, φ)` solving `φ_graph θ (u_inv θ φ) = φ` for `|θ| < 3π`. -/
noncomputable def u_inv (θ φ : ℝ) : ℝ :=
  open Classical in
  if h : |θ| < 3 * Real.pi then
    (Equiv.ofBijective (fun u => D.φ_graph θ u)
      (show Function.Bijective (fun u => D.φ_graph θ u) from
        ⟨(D.φ_graph_bijective h).1.injective, (D.φ_graph_bijective h).2⟩)).symm φ
  else 0

lemma φ_graph_u_inv {θ : ℝ} (hθ : |θ| < 3 * Real.pi) (φ : ℝ) : D.φ_graph θ (D.u_inv θ φ) = φ := by
  unfold u_inv; split_ifs with h
  · exact (Equiv.ofBijective _ (show Function.Bijective (fun u => D.φ_graph θ u) from
      ⟨(D.φ_graph_bijective h).1.injective, (D.φ_graph_bijective h).2⟩)).apply_symm_apply φ
  · exact (h hθ).elim

lemma u_inv_φ_graph {θ : ℝ} (hθ : |θ| < 3 * Real.pi) (u : ℝ) : D.u_inv θ (D.φ_graph θ u) = u := by
  unfold u_inv; split_ifs with h
  · exact (Equiv.ofBijective _ (show Function.Bijective (fun u => D.φ_graph θ u) from
      ⟨(D.φ_graph_bijective h).1.injective, (D.φ_graph_bijective h).2⟩)).symm_apply_apply u
  · exact (h hθ).elim

lemma u_inv_smooth :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.u_inv p.1 p.2) {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)} := by
  let S_θ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)}
  have hS_open : IsOpen S_θ := isOpen_Ioo.preimage continuous_fst
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, D.φ_graph p.1 p.2)
  let Φ_inv : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, D.u_inv p.1 p.2)
  have hΦ_cd : ContDiffOn ℝ ∞ Φ S_θ := contDiffOn_fst.prodMk D.φ_graph_r_graph_smooth.1
  have hleft : ∀ p ∈ S_θ, Φ_inv (Φ p) = p := fun p hp => Prod.ext rfl (D.u_inv_φ_graph (abs_lt.mpr hp) p.2)
  have hright : ∀ p ∈ S_θ, Φ (Φ_inv p) = p := fun p hp => Prod.ext rfl (D.φ_graph_u_inv (abs_lt.mpr hp) p.2)
  have hΦinv_cd : ContDiffOn ℝ ∞ Φ_inv S_θ := by
    intro q hq
    set p := Φ_inv q
    have hp_S : p ∈ S_θ := hq
    have hdiff : DifferentiableAt ℝ (fun x : ℝ × ℝ => D.φ_graph x.1 x.2) p :=
      (D.φ_graph_r_graph_smooth.1.differentiableOn (by simp) p hp_S).differentiableAt (hS_open.mem_nhds hp_S)
    set a := fderiv ℝ (fun x : ℝ × ℝ => D.φ_graph x.1 x.2) p (1, 0)
    set b := fderiv ℝ (fun x : ℝ × ℝ => D.φ_graph x.1 x.2) p (0, 1)
    have hb_eq : b = deriv (fun u => D.φ_graph p.1 u) p.2 := by
      have hl : HasDerivAt (fun u : ℝ => (p.1, u)) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      have hc := hdiff.hasFDerivAt.comp_hasDerivAt p.2 hl
      exact hc.deriv.symm
    have hb_ne : b ≠ 0 := by rw [hb_eq]; exact (D.hφ_graph_mono p.1 p.2 (abs_lt.mpr hp_S).le).ne'
    let L := lowerTriCLE a b hb_ne
    have hfd : HasFDerivAt Φ (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
      have hfd1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
      have hfd2 : HasFDerivAt (fun x : ℝ × ℝ => D.φ_graph x.1 x.2)
          (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have h := hdiff.hasFDerivAt
        convert h using 1
        ext <;> simp [a, b]
      exact hfd1.prodMk hfd2
    have hcd_p : ContDiffAt ℝ ∞ Φ p := (hΦ_cd p hp_S).contDiffAt (hS_open.mem_nhds hp_S)
    have hloc := hcd_p.to_localInverse hfd (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hright_ev : ∀ᶠ y in 𝓝 (Φ p), Φ (hcd_p.localInverse hfd (by simp) y) = y := by
      have hmem := hcd_p.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
      filter_upwards [(hcd_p.toOpenPartialHomeomorph Φ hfd (by simp)).open_target.mem_nhds hmem] with y hy
      exact (hcd_p.toOpenPartialHomeomorph Φ hfd (by simp)).right_inv hy
    rw [hright q hq] at hloc hright_ev
    refine (hloc.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hsrc_ev : ∀ᶠ y in 𝓝 q, hcd_p.localInverse hfd (by simp) y ∈ S_θ := by
      have hcont_inv : ContinuousAt (hcd_p.localInverse hfd (by simp)) q := hloc.continuousAt
      have hval_p : hcd_p.localInverse hfd (by simp) q = p := by
        conv_lhs => rw [← hright q hq]
        exact hcd_p.localInverse_apply_image hfd (by simp)
      exact hcont_inv.eventually (hS_open.mem_nhds (by rwa [hval_p]))
    filter_upwards [hright_ev, hsrc_ev, hS_open.mem_nhds hq] with y hy hyS hyq
    have h1 := hleft _ hyS
    rw [hy] at h1
    exact h1
  exact contDiffOn_snd (s := Set.univ).comp hΦinv_cd (fun _ _ => trivial)

/-- Local `2π`-periodicity of `r_graph θ (u_inv θ φ)` whenever both `|θ| < 3π` and `|θ + 2π| < 3π`. -/
private lemma r_graph_u_inv_shift {θ : ℝ} (hθ : |θ| < 3 * Real.pi) (hθ2 : |θ + 2 * Real.pi| < 3 * Real.pi)
    (φ : ℝ) :
    D.r_graph (θ + 2 * Real.pi) (D.u_inv (θ + 2 * Real.pi) φ) = D.r_graph θ (D.u_inv θ φ) := by
  set u := D.u_inv (θ + 2 * Real.pi) φ
  have h1 : D.φ_graph θ (D.X_ret u (D.h u)) = φ := by
    rw [← (D.φ_graph_r_graph_shift_θ hθ.le hθ2.le u).1]
    exact D.φ_graph_u_inv hθ2 φ
  have hu_eq : D.u_inv θ φ = D.X_ret u (D.h u) := by
    rw [← h1, D.u_inv_φ_graph hθ]
  rw [(D.φ_graph_r_graph_shift_θ hθ.le hθ2.le u).2, ← hu_eq]

/-- The `C^∞` `(2π, 2π)`-periodic radial graph `R(θ, φ)` of the suspended torus, defined globally
on `ℝ × ℝ` by reducing `θ` modulo `2π` into `[0, 2π)`. -/
noncomputable def collarGraphR (p : ℝ × ℝ) : ℝ :=
  let k : ℤ := ⌊p.1 / (2 * Real.pi)⌋
  D.r_graph (p.1 - 2 * Real.pi * (k : ℝ)) (D.u_inv (p.1 - 2 * Real.pi * (k : ℝ)) p.2)

/-- Around any `θ₀ ∈ ℝ`, `collarGraphR` agrees on `(θ₀ - π/4, θ₀ + π/4) × ℝ` with the local smooth
branch `r_graph (θ - 2π m) (u_inv (θ - 2π m) φ)` where `m = ⌊(θ₀ + π/2) / (2π)⌋`. -/
private lemma collarGraphR_eq_loc_near (θ₀ : ℝ) :
    let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
    ∀ θ ∈ Ioo (θ₀ - Real.pi / 4) (θ₀ + Real.pi / 4), ∀ φ : ℝ,
      θ - 2 * Real.pi * (m : ℝ) ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧
      D.collarGraphR (θ, φ) =
        D.r_graph (θ - 2 * Real.pi * (m : ℝ)) (D.u_inv (θ - 2 * Real.pi * (m : ℝ)) φ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
  have hm_lo : (m : ℝ) * (2 * Real.pi) ≤ θ₀ + Real.pi / 2 :=
    (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
  have hm_hi : θ₀ + Real.pi / 2 < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
  dsimp only
  intro θ hθ φ
  set θ' := θ - 2 * Real.pi * (m : ℝ)
  have hθ'_lo : -(3 * Real.pi / 4) < θ' := by dsimp only [θ']; linarith [hθ.1, hm_hi]
  have hθ'_hi : θ' < 7 * Real.pi / 4 := by dsimp only [θ']; linarith [hθ.2, hm_lo]
  have hθ'_in : θ' ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hθ'_in, ?_⟩
  unfold collarGraphR
  dsimp only
  by_cases h0 : 0 ≤ θ'
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [hfl]
  · push Not at h0
    have hfl : ⌊θ / (2 * Real.pi)⌋ = m - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
      push_cast
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [hfl]
    have harg : θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) = θ' + 2 * Real.pi := by
      push_cast; dsimp only [θ']; ring
    rw [harg]
    exact D.r_graph_u_inv_shift (abs_lt.mpr hθ'_in)
      (abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) φ

lemma collarGraphR_eq_loc_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) (φ : ℝ) :
    D.collarGraphR (θ, φ) = D.r_graph θ (D.u_inv θ φ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold collarGraphR; dsimp only
  rcases eq_or_lt_of_le hθ.2 with rfl | hlt
  · have hfl : ⌊(2 * Real.pi) / (2 * Real.pi)⌋ = 1 := by rw [div_self h2pi_pos.ne']; norm_num
    rw [hfl]; simp only [Int.cast_one, mul_one, sub_self]
    have h := D.r_graph_u_inv_shift (θ := 0)
      (by simp [Real.pi_pos]) (by rw [zero_add, abs_of_pos h2pi_pos]; linarith [Real.pi_pos]) φ
    simpa only [zero_add] using h.symm
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
      simp [hθ.1, hlt]
    rw [hfl]; simp

theorem collarGraphR_smooth : ContDiff ℝ ∞ D.collarGraphR := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨θ₀, φ₀⟩
  let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
  have hnear := D.collarGraphR_eq_loc_near θ₀
  let S_θ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)}
  have hS_open : IsOpen S_θ := isOpen_Ioo.preimage continuous_fst
  have hloc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => D.r_graph p.1 (D.u_inv p.1 p.2)) S_θ :=
    D.φ_graph_r_graph_smooth.2.comp (contDiffOn_fst.prodMk D.u_inv_smooth) fun p hp => hp
  have hshift_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 - 2 * Real.pi * (m : ℝ), p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hmem0 : (θ₀ - 2 * Real.pi * (m : ℝ), φ₀) ∈ S_θ :=
    (hnear θ₀ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ φ₀).1
  have hcd_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      D.r_graph (p.1 - 2 * Real.pi * (m : ℝ)) (D.u_inv (p.1 - 2 * Real.pi * (m : ℝ)) p.2)) (θ₀, φ₀) :=
    ContDiffAt.comp (g := fun p : ℝ × ℝ => D.r_graph p.1 (D.u_inv p.1 p.2)) (θ₀, φ₀)
      ((hloc_cd _ hmem0).contDiffAt (hS_open.mem_nhds hmem0)) hshift_cd.contDiffAt
  refine hcd_at.congr_of_eventuallyEq ?_
  have hnb : {p : ℝ × ℝ | p.1 ∈ Ioo (θ₀ - Real.pi / 4) (θ₀ + Real.pi / 4)} ∈ 𝓝 (θ₀, φ₀) :=
    (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  filter_upwards [hnb] with p hp
  exact (hnear p.1 hp p.2).2

theorem collarGraphR_periodic (θ φ : ℝ) :
    D.collarGraphR (θ + 2 * Real.pi, φ) = D.collarGraphR (θ, φ) ∧
    D.collarGraphR (θ, φ + 2 * Real.pi) = D.collarGraphR (θ, φ) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  constructor
  · unfold collarGraphR; dsimp only
    have hfl : ⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ + 1 := by
      rw [add_div, div_self h2pi_pos.ne', Int.floor_add_one]
    rw [hfl]
    have harg : θ + 2 * Real.pi - 2 * Real.pi * ((⌊θ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) =
        θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) := by push_cast; ring
    rw [harg]
  · unfold collarGraphR; dsimp only
    set θ' := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
    have hθ'_lo : 0 ≤ θ' := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi)))
      dsimp only [θ']; linarith
    have hθ'_hi : θ' < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      dsimp only [θ']; linarith
    have hθ'_lt : |θ'| < 3 * Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hu_eq : D.u_inv θ' (φ + 2 * Real.pi) = D.u_inv θ' φ + 1 := by
      have h1 : D.φ_graph θ' (D.u_inv θ' φ + 1) = φ + 2 * Real.pi := by
        rw [(D.φ_graph_r_graph_equiv_u hθ'_lt.le _).1, D.φ_graph_u_inv hθ'_lt]
      rw [← h1, D.u_inv_φ_graph hθ'_lt]
    rw [hu_eq, (D.φ_graph_r_graph_equiv_u hθ'_lt.le _).2]

theorem collarGraphR_bounds (θ φ : ℝ) :
    1 / (2 * (D.N : ℝ) + D.s_hi) < D.collarGraphR (θ, φ) ∧
    D.collarGraphR (θ, φ) < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
    0 < D.collarGraphR (θ, φ) ∧ D.collarGraphR (θ, φ) < 1 / 4 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold collarGraphR; dsimp only
  set θ' := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  have hθ'_lo : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_hi : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  exact D.r_graph_bounds (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) (D.u_inv θ' φ)

/-- The suspended `C^∞` embedded two-torus in `M ⊆ Euc n`. -/
noncomputable def collarTorus : EmbeddedTorus ∞ 2 n M :=
  chart.mkTorus D.collarGraphR D.collarGraphR_smooth D.collarGraphR_periodic
    (fun θ φ => ⟨(D.collarGraphR_bounds θ φ).2.2.1, (D.collarGraphR_bounds θ φ).2.2.2⟩)

/-! ### 5. Global torus flow coordinates `(φ_torus, r_torus)`, return time `τ`, Diophantine conjugacy, and invariance -/

lemma H_surj : Function.Surjective D.H := by
  have hH_int : ∀ (u : ℝ) (k : ℤ), D.H (u + (k : ℝ)) = D.H u + (k : ℝ) := by
    intro u k
    have hsub : ∀ y, D.H (y - 1) = D.H y - 1 := fun y => by
      have := D.hH_equiv (y - 1); rw [sub_add_cancel] at this; linarith
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · induction m with
      | zero => simp
      | succ m ih => rw [show u + (((m + 1 : ℕ) : ℤ) : ℝ) = (u + ((m : ℤ) : ℝ)) + 1 by push_cast; ring,
          D.hH_equiv, ih]; push_cast; ring
    · induction m with
      | zero => simp
      | succ m ih => rw [show u + ((-(m + 1 : ℕ) : ℤ) : ℝ) = (u + ((-(m : ℕ) : ℤ) : ℝ)) - 1 by push_cast; ring,
          hsub, ih]; push_cast; ring
  intro w
  obtain ⟨M, hM⟩ := exists_nat_gt (|w - D.H 0| + 1)
  have hlo : D.H (-(M : ℝ)) ≤ w := by
    have h1 := hH_int 0 (-(M : ℤ)); simp only [zero_add, Int.cast_neg, Int.cast_natCast] at h1
    rw [h1]; linarith [(abs_le.mp (le_refl |w - D.H 0|)).1]
  have hhi : w ≤ D.H (M : ℝ) := by
    have h1 := hH_int 0 (M : ℤ); simp only [zero_add, Int.cast_natCast] at h1
    rw [h1]; linarith [(abs_le.mp (le_refl |w - D.H 0|)).2]
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc
    (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ))
    D.hH_smooth.continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨u, hu⟩

/-- Global `C^∞` torus angle `φ_torus(θ, u)` (in Diophantine `H`-coordinates), extending
`φ_graph θ (H u)` to all `θ ∈ ℝ` via `H(u + α) = X_ret(H u, h(H u))`. -/
noncomputable def φ_torus (θ u : ℝ) : ℝ :=
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  D.φ_graph (θ - 2 * Real.pi * (k : ℝ)) (D.H (u + (k : ℝ) * D.α))

/-- Global `C^∞` torus radius `r_torus(θ, u)` (in Diophantine `H`-coordinates), extending
`r_graph θ (H u)` to all `θ ∈ ℝ`. -/
noncomputable def r_torus (θ u : ℝ) : ℝ :=
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  D.r_graph (θ - 2 * Real.pi * (k : ℝ)) (D.H (u + (k : ℝ) * D.α))

private lemma φ_torus_r_torus_eq_loc_near (θ₀ : ℝ) :
    let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
    ∀ θ ∈ Ioo (θ₀ - Real.pi / 4) (θ₀ + Real.pi / 4), ∀ u : ℝ,
      θ - 2 * Real.pi * (m : ℝ) ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧
      D.φ_torus θ u = D.φ_graph (θ - 2 * Real.pi * (m : ℝ)) (D.H (u + (m : ℝ) * D.α)) ∧
      D.r_torus θ u = D.r_graph (θ - 2 * Real.pi * (m : ℝ)) (D.H (u + (m : ℝ) * D.α)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
  have hm_lo : (m : ℝ) * (2 * Real.pi) ≤ θ₀ + Real.pi / 2 :=
    (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
  have hm_hi : θ₀ + Real.pi / 2 < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
  dsimp only
  intro θ hθ u
  set θ' := θ - 2 * Real.pi * (m : ℝ)
  have hθ'_lo : -(3 * Real.pi / 4) < θ' := by dsimp only [θ']; linarith [hθ.1, hm_hi]
  have hθ'_hi : θ' < 7 * Real.pi / 4 := by dsimp only [θ']; linarith [hθ.2, hm_lo]
  have hθ'_in : θ' ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  refine ⟨hθ'_in, ?_⟩
  unfold φ_torus r_torus
  dsimp only
  by_cases h0 : 0 ≤ θ'
  · have hfl : ⌊θ / (2 * Real.pi)⌋ = m := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
    rw [hfl]; exact ⟨rfl, rfl⟩
  · push Not at h0
    have hfl : ⌊θ / (2 * Real.pi)⌋ = m - 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
      push_cast; exact ⟨by linarith [Real.pi_pos], by linarith⟩
    rw [hfl]
    have harg : θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) = θ' + 2 * Real.pi := by
      push_cast; dsimp only [θ']; ring
    have hu_arg : u + ((m - 1 : ℤ) : ℝ) * D.α + D.α = u + (m : ℝ) * D.α := by push_cast; ring
    have hsh := D.φ_graph_r_graph_shift_θ (θ := θ') (abs_lt.mpr hθ'_in).le
      (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) (D.H (u + ((m - 1 : ℤ) : ℝ) * D.α))
    have hX : D.X_ret (D.H (u + ((m - 1 : ℤ) : ℝ) * D.α)) (D.h (D.H (u + ((m - 1 : ℤ) : ℝ) * D.α))) =
        D.H (u + (m : ℝ) * D.α) := by
      rw [← hu_arg]; exact (D.hH_conj _).symm
    rw [harg, hsh.1, hsh.2, hX]
    exact ⟨rfl, rfl⟩

lemma φ_torus_r_torus_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => D.φ_torus p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => D.r_torus p.1 p.2) := by
  let S_θ : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)}
  have hS_open : IsOpen S_θ := isOpen_Ioo.preimage continuous_fst
  constructor <;> (rw [contDiff_iff_contDiffAt]; intro ⟨θ₀, u₀⟩)
  · let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
    have hnear := D.φ_torus_r_torus_eq_loc_near θ₀
    have hmem0 : (θ₀ - 2 * Real.pi * (m : ℝ), D.H (u₀ + (m : ℝ) * D.α)) ∈ S_θ :=
      (hnear θ₀ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ u₀).1
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 - 2 * Real.pi * (m : ℝ), D.H (p.2 + (m : ℝ) * D.α))) :=
      (contDiff_fst.sub contDiff_const).prodMk (D.hH_smooth.comp (contDiff_snd.add contDiff_const))
    have hcd_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        D.φ_graph (p.1 - 2 * Real.pi * (m : ℝ)) (D.H (p.2 + (m : ℝ) * D.α))) (θ₀, u₀) :=
      ContDiffAt.comp (g := fun p : ℝ × ℝ => D.φ_graph p.1 p.2) (θ₀, u₀)
        ((D.φ_graph_r_graph_smooth.1 _ hmem0).contDiffAt (hS_open.mem_nhds hmem0)) hmap.contDiffAt
    refine hcd_at.congr_of_eventuallyEq ?_
    have hnb : {p : ℝ × ℝ | p.1 ∈ Ioo (θ₀ - Real.pi / 4) (θ₀ + Real.pi / 4)} ∈ 𝓝 (θ₀, u₀) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [hnb] with p hp
    exact (hnear p.1 hp p.2).2.1
  · let m : ℤ := ⌊(θ₀ + Real.pi / 2) / (2 * Real.pi)⌋
    have hnear := D.φ_torus_r_torus_eq_loc_near θ₀
    have hmem0 : (θ₀ - 2 * Real.pi * (m : ℝ), D.H (u₀ + (m : ℝ) * D.α)) ∈ S_θ :=
      (hnear θ₀ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ u₀).1
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 - 2 * Real.pi * (m : ℝ), D.H (p.2 + (m : ℝ) * D.α))) :=
      (contDiff_fst.sub contDiff_const).prodMk (D.hH_smooth.comp (contDiff_snd.add contDiff_const))
    have hcd_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
        D.r_graph (p.1 - 2 * Real.pi * (m : ℝ)) (D.H (p.2 + (m : ℝ) * D.α))) (θ₀, u₀) :=
      ContDiffAt.comp (g := fun p : ℝ × ℝ => D.r_graph p.1 p.2) (θ₀, u₀)
        ((D.φ_graph_r_graph_smooth.2 _ hmem0).contDiffAt (hS_open.mem_nhds hmem0)) hmap.contDiffAt
    refine hcd_at.congr_of_eventuallyEq ?_
    have hnb : {p : ℝ × ℝ | p.1 ∈ Ioo (θ₀ - Real.pi / 4) (θ₀ + Real.pi / 4)} ∈ 𝓝 (θ₀, u₀) :=
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    filter_upwards [hnb] with p hp
    exact (hnear p.1 hp p.2).2.2

lemma r_torus_bounds (θ u : ℝ) :
    1 / (2 * (D.N : ℝ) + D.s_hi) < D.r_torus θ u ∧
    D.r_torus θ u < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
    0 < D.r_torus θ u ∧ D.r_torus θ u < 1 / 4 := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold r_torus
  set θ' := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  have hθ'_lo : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_hi : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  exact D.r_graph_bounds (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩) _

lemma φ_torus_r_torus_equiv_u (θ u : ℝ) :
    D.φ_torus θ (u + 1) = D.φ_torus θ u + 2 * Real.pi ∧
    D.r_torus θ (u + 1) = D.r_torus θ u := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold φ_torus r_torus; dsimp only
  set θ' := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  have hθ'_lo : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_hi : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_le : |θ'| ≤ 3 * Real.pi := abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have harg : u + 1 + (⌊θ / (2 * Real.pi)⌋ : ℝ) * D.α = (u + (⌊θ / (2 * Real.pi)⌋ : ℝ) * D.α) + 1 := by ring
  rw [harg, D.hH_equiv]
  exact D.φ_graph_r_graph_equiv_u hθ'_le _

lemma φ_torus_r_torus_shift_θ (θ u : ℝ) :
    D.φ_torus (θ + 2 * Real.pi) u = D.φ_torus θ (u + D.α) ∧
    D.r_torus (θ + 2 * Real.pi) u = D.r_torus θ (u + D.α) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold φ_torus r_torus; dsimp only
  have hfl : ⌊(θ + 2 * Real.pi) / (2 * Real.pi)⌋ = ⌊θ / (2 * Real.pi)⌋ + 1 := by
    rw [add_div, div_self h2pi_pos.ne', Int.floor_add_one]
  rw [hfl]
  have harg1 : θ + 2 * Real.pi - 2 * Real.pi * ((⌊θ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) =
      θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ) := by push_cast; ring
  have harg2 : u + ((⌊θ / (2 * Real.pi)⌋ + 1 : ℤ) : ℝ) * D.α =
      (u + D.α) + (⌊θ / (2 * Real.pi)⌋ : ℝ) * D.α := by push_cast; ring
  rw [harg1, harg2]
  exact ⟨rfl, rfl⟩

lemma r_torus_eq_collarGraphR (θ u : ℝ) :
    D.r_torus θ u = D.collarGraphR (θ, D.φ_torus θ u) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  unfold collarGraphR φ_torus r_torus; dsimp only
  set θ' := θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ)
  have hθ'_lo : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_hi : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith
  have hθ'_lt : |θ'| < 3 * Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [D.u_inv_φ_graph hθ'_lt]

lemma φ_torus_deriv_u_pos (θ u : ℝ) : 0 < deriv (fun w => D.φ_torus θ w) u := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set θ' := θ - 2 * Real.pi * (k : ℝ)
  have hθ'_lo : 0 ≤ θ' := by
    have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
  have hθ'_hi : θ' < 2 * Real.pi := by
    have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
  have hθ'_lt : |θ'| < 3 * Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hfun : (fun w => D.φ_torus θ w) = fun w => D.φ_graph θ' (D.H (w + (k : ℝ) * D.α)) := rfl
  rw [hfun]
  have hS_open : IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi)} :=
    isOpen_Ioo.preimage continuous_fst
  have hφ_diff : DifferentiableAt ℝ (fun v => D.φ_graph θ' v) (D.H (u + (k : ℝ) * D.α)) := by
    have h := (D.φ_graph_r_graph_smooth.1.differentiableOn (by simp) (θ', D.H (u + (k : ℝ) * D.α))
      (abs_lt.mp hθ'_lt)).differentiableAt (hS_open.mem_nhds (abs_lt.mp hθ'_lt))
    have hl : HasDerivAt (fun v : ℝ => (θ', v)) (0, 1) (D.H (u + (k : ℝ) * D.α)) :=
      (hasDerivAt_const (D.H (u + (k : ℝ) * D.α)) θ').prodMk (hasDerivAt_id (D.H (u + (k : ℝ) * D.α)))
    exact (h.hasFDerivAt.comp_hasDerivAt _ hl).differentiableAt
  have hH_d : HasDerivAt (fun w => D.H (w + (k : ℝ) * D.α)) (deriv D.H (u + (k : ℝ) * D.α)) u := by
    have hsh : HasDerivAt (fun w : ℝ => w + (k : ℝ) * D.α) 1 u := by
      simpa using (hasDerivAt_id u).add_const ((k : ℝ) * D.α)
    simpa [Function.comp_def] using (D.hH_smooth.differentiable (by simp) _).hasDerivAt.comp u hsh
  have hc : HasDerivAt (fun w => D.φ_graph θ' (D.H (w + (k : ℝ) * D.α)))
      (deriv (fun v => D.φ_graph θ' v) (D.H (u + (k : ℝ) * D.α)) * deriv D.H (u + (k : ℝ) * D.α)) u := by
    simpa [Function.comp_def] using hφ_diff.hasDerivAt.comp u hH_d
  rw [hc.deriv]
  exact mul_pos (D.hφ_graph_mono θ' _ hθ'_lt.le) (D.hH_deriv_pos _)

lemma φ_torus_r_torus_ode (θ u : ℝ) :
    HasDerivAt (fun τ => D.φ_torus τ u) (chart.F_φ θ (D.φ_torus θ u) (D.r_torus θ u)) θ ∧
    HasDerivAt (fun τ => D.r_torus τ u) (chart.F_r θ (D.φ_torus θ u) (D.r_torus θ u)) θ := by
  let m : ℤ := ⌊(θ + Real.pi / 2) / (2 * Real.pi)⌋
  have hnear := D.φ_torus_r_torus_eq_loc_near θ
  have hθ_in : θ ∈ Ioo (θ - Real.pi / 4) (θ + Real.pi / 4) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ⟨hθ'_in, hφ0, hr0⟩ := hnear θ hθ_in u
  set θ' := θ - 2 * Real.pi * (m : ℝ)
  set w := D.H (u + (m : ℝ) * D.α)
  have hm := Ioo_subset_Icc_self (D.hh_mem w)
  have hθ'_le : |θ'| ≤ 3 * Real.pi := (abs_lt.mpr hθ'_in).le
  have ⟨hdx, hds⟩ := D.hsol_ode (2 * Real.pi * w) (D.h w) hm θ' hθ'_le
  have hsh : HasDerivAt (fun τ : ℝ => τ - 2 * Real.pi * (m : ℝ)) 1 θ := by
    simpa using (hasDerivAt_id θ).sub_const (2 * Real.pi * (m : ℝ))
  have hV_per_int : ∀ (x s : ℝ), s ∈ Ioo D.s_lo D.s_hi →
      D.V_x θ' x s = D.V_x θ x s ∧ D.V_s θ' x s = D.V_s θ x s := fun x s hs => by
    have hθ_eq : θ = θ' + 2 * Real.pi * (m : ℝ) := by dsimp only [θ']; ring
    rw [hθ_eq]
    exact ⟨(periodic_int_add_two_pi (f := fun a => D.V_x a x s) (fun a => (D.hV_per a x s hs).1) θ' m).symm,
           (periodic_int_add_two_pi (f := fun a => D.V_s a x s) (fun a => (D.hV_per a x s hs).2.2.1) θ' m).symm⟩
  have hdx_sh : HasDerivAt (fun τ => D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
      (D.V_x θ (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))) θ := by
    have hc := hdx.scomp θ hsh
    have hv := (hV_per_int (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))
      (D.hsol_mem θ' (2 * Real.pi * w) (D.h w) hθ'_le hm)).1
    simpa [Function.comp_def, θ', hv] using hc
  have hds_sh : HasDerivAt (fun τ => D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
      (D.V_s θ (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))) θ := by
    have hc := hds.scomp θ hsh
    have hv := (hV_per_int (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))
      (D.hsol_mem θ' (2 * Real.pi * w) (D.h w) hθ'_le hm)).2
    simpa [Function.comp_def, θ', hv] using hc
  have ⟨hdφ_loc, hdr_loc⟩ := D.hpush_ode
    (x := fun τ => D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
    (s := fun τ => D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
    (D.hsol_mem θ' (2 * Real.pi * w) (D.h w) hθ'_le hm) hdx_sh hds_sh
  have hΔ_per_int : ∀ τ ∈ Ioo (θ - Real.pi / 4) (θ + Real.pi / 4),
      D.Δφ τ (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
        (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)) =
      D.Δφ (τ - 2 * Real.pi * (m : ℝ)) (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
        (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)) ∧
      D.Δs τ (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
        (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)) =
      D.Δs (τ - 2 * Real.pi * (m : ℝ)) (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
        (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)) := by
    intro τ hτ
    have hτ'_in := (hnear τ hτ u).1
    have hsm := D.hsol_mem (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w) (abs_lt.mpr hτ'_in).le hm
    set xτ := D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)
    set sτ := D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)
    have hτ_eq : τ = (τ - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ) := by ring
    constructor
    · rw [show D.Δφ τ xτ sτ = D.Δφ ((τ - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ)) xτ sτ by rw [← hτ_eq]]
      exact periodic_int_add_two_pi (f := fun a => D.Δφ a xτ sτ) (fun a => (D.hΔ_per a xτ sτ hsm).1) _ m
    · rw [show D.Δs τ xτ sτ = D.Δs ((τ - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ)) xτ sτ by rw [← hτ_eq]]
      exact periodic_int_add_two_pi (f := fun a => D.Δs a xτ sτ) (fun a => (D.hΔ_per a xτ sτ hsm).2.2.1) _ m
  have hΔ0 := hΔ_per_int θ hθ_in
  have hev_φ : (fun τ => D.φ_torus τ u) =ᶠ[𝓝 θ]
      (fun τ => D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w) +
        D.Δφ τ (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
          (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ_in] with τ hτ
    rw [(hnear τ hτ u).2.1, (hΔ_per_int τ hτ).1]; rfl
  have hev_r : (fun τ => D.r_torus τ u) =ᶠ[𝓝 θ]
      (fun τ => 1 / (2 * (D.N : ℝ) + D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w) +
        D.Δs τ (D.x_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w))
          (D.s_sol (τ - 2 * Real.pi * (m : ℝ)) (2 * Real.pi * w) (D.h w)))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ_in] with τ hτ
    rw [(hnear τ hτ u).2.2, (hΔ_per_int τ hτ).2]; rfl
  have hφ_eq0 : D.x_sol θ' (2 * Real.pi * w) (D.h w) +
      D.Δφ θ (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w)) =
      D.φ_torus θ u := by
    rw [hφ0, hΔ0.1]; rfl
  have hr_eq0 : 1 / (2 * (D.N : ℝ) + D.s_sol θ' (2 * Real.pi * w) (D.h w) +
      D.Δs θ (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))) =
      D.r_torus θ u := by
    rw [hr0, hΔ0.2]; rfl
  exact ⟨(hdφ_loc.congr_of_eventuallyEq hev_φ).congr_deriv (by dsimp only; rw [hφ_eq0, hr_eq0]),
         (hdr_loc.congr_of_eventuallyEq hev_r).congr_deriv (by dsimp only; rw [hφ_eq0, hr_eq0])⟩

theorem collarTorus_carrier_eq :
    D.collarTorus.carrier =
      Set.range (fun p : ℝ × ℝ => chart.Ψ p.1 (D.φ_torus p.1 p.2) (D.r_torus p.1 p.2)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  ext q
  simp only [EmbeddedTorus.carrier, Set.mem_range, collarTorus, chart.hmkTorus_param]
  constructor
  · rintro ⟨v, rfl⟩
    set θ := 2 * Real.pi * v.ofLp 0
    set φ := 2 * Real.pi * v.ofLp 1
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ' := θ - 2 * Real.pi * (k : ℝ)
    have hθ'_lo : 0 ≤ θ' := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
    have hθ'_hi : θ' < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
    have hθ'_lt : |θ'| < 3 * Real.pi := abs_lt.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    obtain ⟨u1, hu1⟩ := D.H_surj (D.u_inv θ' φ)
    refine ⟨(θ, u1 - (k : ℝ) * D.α), ?_⟩
    have hφ_eq : D.φ_torus θ (u1 - (k : ℝ) * D.α) = φ := by
      unfold φ_torus; dsimp only; rw [sub_add_cancel, hu1]; exact D.φ_graph_u_inv hθ'_lt φ
    have hr_eq : D.r_torus θ (u1 - (k : ℝ) * D.α) = D.collarGraphR (θ, φ) := by
      rw [D.r_torus_eq_collarGraphR, hφ_eq]
    rw [hφ_eq, hr_eq]
  · rintro ⟨⟨θ, u⟩, rfl⟩
    refine ⟨WithLp.toLp 2 ![θ / (2 * Real.pi), D.φ_torus θ u / (2 * Real.pi)], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi_pos.ne',
      ← D.r_torus_eq_collarGraphR]

/-- Speed of `θ` on the invariant torus parametrized by `(θ, u)` (in Diophantine `H`-coordinates). -/
noncomputable def w_torus (p : ℝ × ℝ) : ℝ :=
  chart.W_speed p.1 (D.φ_torus p.1 p.2) (D.r_torus p.1 p.2)

lemma w_torus_smooth : ContDiff ℝ ∞ D.w_torus :=
  chart.hW_smooth.comp_contDiff
    (contDiff_fst.prodMk (D.φ_torus_r_torus_smooth.1.prodMk D.φ_torus_r_torus_smooth.2)) fun p =>
    ⟨(D.r_torus_bounds p.1 p.2).2.2.1, (D.r_torus_bounds p.1 p.2).2.2.2⟩

lemma w_torus_per_u (θ u : ℝ) : D.w_torus (θ, u + 1) = D.w_torus (θ, u) := by
  unfold w_torus
  rw [(D.φ_torus_r_torus_equiv_u θ u).1, (D.φ_torus_r_torus_equiv_u θ u).2, (chart.hW_per _ _ _).2]

lemma w_torus_shift_θ (θ u : ℝ) : D.w_torus (θ + 2 * Real.pi, u) = D.w_torus (θ, u + D.α) := by
  unfold w_torus
  rw [(D.φ_torus_r_torus_shift_θ θ u).1, (D.φ_torus_r_torus_shift_θ θ u).2, (chart.hW_per _ _ _).1]

lemma w_torus_bounds : ∃ w_min w_max : ℝ, 0 < w_min ∧ ∀ θ u : ℝ,
    w_min ≤ D.w_torus (θ, u) ∧ D.w_torus (θ, u) ≤ w_max := by
  have hK : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKne : (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨p_min, _, hp_min⟩ := hK.exists_isMinOn hKne D.w_torus_smooth.continuous.continuousOn
  obtain ⟨p_max, _, hp_max⟩ := hK.exists_isMaxOn hKne D.w_torus_smooth.continuous.continuousOn
  have hw_pos : ∀ θ u, 0 < D.w_torus (θ, u) := fun θ u =>
    chart.hW_pos θ _ _ (D.r_torus_bounds θ u).2.2.1 (D.r_torus_bounds θ u).2.2.2
  -- Shift any (θ, u) into [0, 2π] × [0, 1] using w_torus_shift_θ and w_torus_per_u
  have hshift_int : ∀ (k : ℤ) (θ u : ℝ),
      D.w_torus (θ + 2 * Real.pi * (k : ℝ), u) = D.w_torus (θ, u + (k : ℝ) * D.α) := by
    intro k
    have hsub : ∀ a b : ℝ, D.w_torus (a - 2 * Real.pi, b) = D.w_torus (a, b - D.α) := fun a b => by
      have := D.w_torus_shift_θ (a - 2 * Real.pi) (b - D.α)
      rw [sub_add_cancel, sub_add_cancel] at this; exact this.symm
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · induction m with
      | zero => intro θ u; simp
      | succ m ih =>
        intro θ u
        rw [show θ + 2 * Real.pi * (((m + 1 : ℕ) : ℤ) : ℝ) =
            (θ + 2 * Real.pi * ((m : ℤ) : ℝ)) + 2 * Real.pi by push_cast; ring,
          D.w_torus_shift_θ, ih]; congr 1; ext <;> [rfl; (push_cast; ring)]
    · induction m with
      | zero => intro θ u; simp
      | succ m ih =>
        intro θ u
        rw [show θ + 2 * Real.pi * ((-(m + 1 : ℕ) : ℤ) : ℝ) =
            (θ + 2 * Real.pi * ((-(m : ℕ) : ℤ) : ℝ)) - 2 * Real.pi by push_cast; ring,
          hsub, ih]; congr 1; ext <;> [rfl; (push_cast; ring)]
  refine ⟨D.w_torus p_min, D.w_torus p_max, hw_pos p_min.1 p_min.2, fun θ u => ?_⟩
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  set θ' : ℝ := θ - 2 * Real.pi * (k : ℝ)
  set u1 : ℝ := u + (k : ℝ) * D.α
  let m : ℤ := ⌊u1⌋
  set u' : ℝ := u1 - (m : ℝ)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    have h1' : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp h1
    have h2' : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp h2
    exact ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
  have hu'_mem : u' ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le u1), le_of_lt (by linarith [Int.lt_floor_add_one u1])⟩
  have heq : D.w_torus (θ, u) = D.w_torus (θ', u') := by
    have hθ_eq : θ = θ' + 2 * Real.pi * (k : ℝ) := by dsimp only [θ']; ring
    rw [hθ_eq, hshift_int]
    have hu_eq : u1 = u' + (m : ℝ) := by dsimp only [u']; ring
    change D.w_torus (θ', u1) = D.w_torus (θ', u')
    rw [hu_eq]
    exact periodic_add_int (f := fun z => D.w_torus (θ', z)) (fun z => D.w_torus_per_u θ' z) u' m
  rw [heq]
  exact ⟨hp_min ⟨hθ'_mem, hu'_mem⟩, hp_max ⟨hθ'_mem, hu'_mem⟩⟩

/-- Global smooth `θ`-time flow `(t, u) ↦ θ_of_t (t, u)` on the torus, and smooth return time `τ(u)`. -/
private lemma exists_torus_time_param :
    ∃ (θ_of_t : ℝ × ℝ → ℝ) (τ : ℝ → ℝ),
      ContDiff ℝ ∞ θ_of_t ∧ ContDiff ℝ ∞ τ ∧
      (∀ u, θ_of_t (0, u) = 0) ∧
      (∀ t u, HasDerivAt (fun s => θ_of_t (s, u)) (D.w_torus (θ_of_t (t, u), u)) t) ∧
      (∀ t u, θ_of_t (t, u + 1) = θ_of_t (t, u)) ∧
      (∀ u, 0 < τ u ∧ τ (u + 1) = τ u ∧ θ_of_t (τ u, u) = 2 * Real.pi) ∧
      (∀ t u, θ_of_t (t + τ u, u) = θ_of_t (t, u + D.α) + 2 * Real.pi) ∧
      (∀ u, StrictMono (fun t => θ_of_t (t, u)) ∧ Function.Surjective (fun t => θ_of_t (t, u))) := by
  obtain ⟨w_min, w_max, hw_min_pos, hw_bd⟩ := D.w_torus_bounds
  have hex_traj : ∀ (θ₀ u : ℝ), ∃ γ : ℝ → ℝ, γ 0 = θ₀ ∧
      ∀ t : ℝ, HasDerivAt γ (D.w_torus (γ t, u)) t := by
    intro θ₀ u
    let m : Euc 1 → ℝ := fun x => D.w_torus (x.ofLp 0, u)
    let γ₀ : ℝ → Euc 1 := fun s => WithLp.toLp 2 ![θ₀ + s]
    have hm_cont : Continuous (fun s => m (γ₀ s)) :=
      D.w_torus_smooth.continuous.comp ((continuous_const.add continuous_id).prodMk continuous_const)
    obtain ⟨σ, hσ0, hσ_d, _, _⟩ := exists_timeReparam_traj hw_min_pos hm_cont
      (fun s => hw_bd (θ₀ + s) u)
    refine ⟨fun t => θ₀ + σ t, by simp [hσ0], fun t => ?_⟩
    have h := (hσ_d t).const_add θ₀
    exact h.congr_deriv (by simp [m, γ₀])
  -- Build global autonomous flow on ℝ × ℝ for V_2(θ, u) = (w_torus (θ, u), 0)
  let V2 : ℝ × ℝ → ℝ × ℝ := fun p => (D.w_torus p, 0)
  have hV2_cd : ContDiff ℝ ∞ V2 := D.w_torus_smooth.prodMk contDiff_const
  choose γ_sol hγ0 hγ_ode using hex_traj
  let Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p => (γ_sol p.1 p.2 t, p.2)
  have hΦ_ode : ∀ p : ℝ × ℝ, ∀ t : ℝ, HasDerivAt (fun s => Φ s p) (V2 (Φ t p)) t := fun p t =>
    (hγ_ode p.1 p.2 t).prodMk (hasDerivAt_const t p.2)
  have hΦ_cd : ContDiff ℝ ∞ (Function.uncurry Φ) := by
    rw [contDiff_iff_contDiffAt]
    intro ⟨t₀, p₀⟩
    set T := |t₀| + 1
    have hcd_loc := contDiffOn_flow_uncurry (E := ℝ × ℝ) isOpen_univ isOpen_univ hV2_cd.contDiffOn
      (by positivity : 0 ≤ T) (fun p _ => Prod.ext (hγ0 p.1 p.2) rfl)
      (fun p _ t _ => ⟨trivial, hΦ_ode p t⟩)
    exact (hcd_loc (t₀, p₀) ⟨⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩, trivial⟩).contDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩, trivial⟩)
  let θ_of_t : ℝ × ℝ → ℝ := fun p => γ_sol 0 p.2 p.1
  have hθ_cd : ContDiff ℝ ∞ θ_of_t :=
    contDiff_fst.comp (hΦ_cd.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)))
  have hθ_0 : ∀ u, θ_of_t (0, u) = 0 := fun u => hγ0 0 u
  have hθ_ode : ∀ t u, HasDerivAt (fun s => θ_of_t (s, u)) (D.w_torus (θ_of_t (t, u), u)) t :=
    fun t u => hγ_ode 0 u t
  have hθ_mono : ∀ u, StrictMono (fun t => θ_of_t (t, u)) := fun u =>
    strictMono_of_deriv_pos fun t => by
      rw [(hθ_ode t u).deriv]; exact lt_of_lt_of_le hw_min_pos (hw_bd _ _).1
  have hθ_surj : ∀ u, Function.Surjective (fun t => θ_of_t (t, u)) := by
    intro u y
    have hcont : Continuous (fun t => θ_of_t (t, u)) :=
      hθ_cd.continuous.comp (continuous_id.prodMk continuous_const)
    have hdiff : Differentiable ℝ (fun t => θ_of_t (t, u)) := fun t => (hθ_ode t u).differentiableAt
    have hgrow : ∀ a b : ℝ, a ≤ b → w_min * (b - a) ≤ θ_of_t (b, u) - θ_of_t (a, u) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope (fun t => θ_of_t (t, u)) hlt
          hcont.continuousOn hdiff.differentiableOn
        have h1 : w_min ≤ deriv (fun t => θ_of_t (t, u)) ξ := by
          rw [(hθ_ode ξ u).deriv]; exact (hw_bd _ _).1
        rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
    set R := (|y| + 1) / w_min
    have hR : 0 ≤ R := by positivity
    have hlo : θ_of_t (-R, u) ≤ y := by
      have h1 := hgrow (-R) 0 (by linarith)
      rw [hθ_0 u] at h1
      have h2 : w_min * (0 - -R) = |y| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
      rw [h2] at h1; linarith [neg_abs_le y]
    have hhi : y ≤ θ_of_t (R, u) := by
      have h1 := hgrow 0 R hR
      rw [hθ_0 u] at h1
      have h2 : w_min * (R - 0) = |y| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
      rw [h2] at h1; linarith [le_abs_self y]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t, ht⟩
  -- Invert (t, u) ↦ (θ_of_t (t, u), u) to get smooth T_time(θ, u) and τ(u) = T_time(2π, u)
  let T_time : ℝ × ℝ → ℝ := fun p =>
    (Equiv.ofBijective (fun t => θ_of_t (t, p.2)) ⟨(hθ_mono p.2).injective, hθ_surj p.2⟩).symm p.1
  have hT_right : ∀ θ u, θ_of_t (T_time (θ, u), u) = θ := fun θ u =>
    (Equiv.ofBijective _ ⟨(hθ_mono u).injective, hθ_surj u⟩).apply_symm_apply θ
  have hT_left : ∀ t u, T_time (θ_of_t (t, u), u) = t := fun t u =>
    (Equiv.ofBijective _ ⟨(hθ_mono u).injective, hθ_surj u⟩).symm_apply_apply t
  have hT_cd : ContDiff ℝ ∞ T_time := by
    let Ψ_t : ℝ × ℝ → ℝ × ℝ := fun p => (p.2, θ_of_t (p.1, p.2))
    let Ψ_t_inv : ℝ × ℝ → ℝ × ℝ := fun p => (T_time (p.2, p.1), p.1)
    have hΨt_cd : ContDiff ℝ ∞ Ψ_t := contDiff_snd.prodMk hθ_cd
    have hleft : ∀ p, Ψ_t_inv (Ψ_t p) = p := fun p => Prod.ext (hT_left p.1 p.2) rfl
    have hright : ∀ p, Ψ_t (Ψ_t_inv p) = p := fun p => Prod.ext rfl (hT_right p.2 p.1)
    have hΨt_inj : Function.Injective Ψ_t := Function.LeftInverse.injective hleft
    have hΨt_inv_cd : ContDiff ℝ ∞ Ψ_t_inv := by
      rw [contDiff_iff_contDiffAt]
      intro q
      set p := Ψ_t_inv q
      have hdiff := hθ_cd.differentiable (by simp) p
      set a := fderiv ℝ θ_of_t p (1, 0)
      set b := fderiv ℝ θ_of_t p (0, 1)
      have ha_eq : a = D.w_torus (θ_of_t p, p.2) := by
        have hl : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        have hc := hdiff.hasFDerivAt.comp_hasDerivAt p.1 hl
        exact hc.unique (hθ_ode p.1 p.2)
      have ha_ne : a ≠ 0 := by rw [ha_eq]; exact (lt_of_lt_of_le hw_min_pos (hw_bd _ _).1).ne'
      let L0 : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hL0_inj : Function.Injective L0 := by
        intro x y hEq
        have h2 : x.2 = y.2 := congrArg Prod.fst hEq
        have h1 : a * x.1 + b * x.2 = a * y.1 + b * y.2 := congrArg Prod.snd hEq
        rw [h2] at h1
        exact Prod.ext (mul_left_cancel₀ ha_ne (by linarith)) h2
      let L := continuousLinearEquiv_of_injective_prod L0 hL0_inj
      have hfd : HasFDerivAt Ψ_t (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
        have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
        have h2 : HasFDerivAt θ_of_t (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
          have h := hdiff.hasFDerivAt
          convert h using 1
          ext <;> simp [a, b]
        exact h1.prodMk h2
      have hcd_p : ContDiffAt ℝ ∞ Ψ_t p := hΨt_cd.contDiffAt
      have hloc := hcd_p.to_localInverse hfd (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hright_ev : ∀ᶠ y in 𝓝 (Ψ_t p), Ψ_t (hcd_p.localInverse hfd (by simp) y) = y := by
        have hmem := hcd_p.image_mem_toOpenPartialHomeomorph_target hfd (by simp)
        filter_upwards [(hcd_p.toOpenPartialHomeomorph Ψ_t hfd (by simp)).open_target.mem_nhds hmem] with y hy
        exact (hcd_p.toOpenPartialHomeomorph Ψ_t hfd (by simp)).right_inv hy
      rw [hright q] at hloc hright_ev
      refine hloc.congr_of_eventuallyEq ?_
      filter_upwards [hright_ev] with y hy
      exact hΨt_inj ((hright y).trans hy.symm)
    exact contDiff_fst.comp (hΨt_inv_cd.comp (contDiff_snd.prodMk contDiff_fst))
  let τ : ℝ → ℝ := fun u => T_time (2 * Real.pi, u)
  have hτ_cd : ContDiff ℝ ∞ τ := hT_cd.comp (contDiff_const.prodMk contDiff_id)
  have hθ_per : ∀ t u, θ_of_t (t, u + 1) = θ_of_t (t, u) := by
    intro t u
    have hV1 : ContDiffOn ℝ 1 (fun θ => D.w_torus (θ, u)) Set.univ :=
      (D.w_torus_smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp) |>.contDiffOn
    exact ode_unique_Icc isOpen_univ hV1 (abs_nonneg t) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ => by rw [← D.w_torus_per_u _ u]; exact hθ_ode s (u + 1))
      (fun s _ => hθ_ode s u) (by simp [θ_of_t, hγ0]) t ⟨neg_abs_le t, le_abs_self t⟩
  have hτ_props : ∀ u, 0 < τ u ∧ τ (u + 1) = τ u ∧ θ_of_t (τ u, u) = 2 * Real.pi := by
    intro u
    have hval : θ_of_t (τ u, u) = 2 * Real.pi := hT_right (2 * Real.pi) u
    have hpos : 0 < τ u := by
      by_contra hle; push Not at hle
      have h1 := (hθ_mono u).monotone hle
      rw [hval, hθ_0 u] at h1; linarith [Real.pi_pos]
    have hper : τ (u + 1) = τ u := by
      apply (hθ_mono (u + 1)).injective
      dsimp only
      rw [hT_right (2 * Real.pi) (u + 1), hθ_per, hval]
    exact ⟨hpos, hper, hval⟩
  have hθ_ret : ∀ t u, θ_of_t (t + τ u, u) = θ_of_t (t, u + D.α) + 2 * Real.pi := by
    intro t u
    have hV1 : ContDiffOn ℝ 1 (fun θ => D.w_torus (θ, u)) Set.univ :=
      (D.w_torus_smooth.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp) |>.contDiffOn
    exact ode_unique_Icc isOpen_univ hV1 (abs_nonneg t) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ => by
        have hsh : HasDerivAt (fun r : ℝ => r + τ u) 1 s := by simpa using (hasDerivAt_id s).add_const (τ u)
        simpa [Function.comp_def] using (hθ_ode (s + τ u) u).scomp s hsh)
      (fun s _ => by
        have h := (hθ_ode s (u + D.α)).add_const (2 * Real.pi)
        rwa [← D.w_torus_shift_θ] at h)
      (by rw [zero_add, (hτ_props u).2.2, hθ_0, zero_add])
      t ⟨neg_abs_le t, le_abs_self t⟩
  exact ⟨θ_of_t, τ, hθ_cd, hτ_cd, hθ_0, hθ_ode, hθ_per, hτ_props, hθ_ret,
    fun u => ⟨hθ_mono u, hθ_surj u⟩⟩

/-- Smooth Diophantine flow conjugacy of `chart.V` on `D.collarTorus`. -/
theorem collarTorus_smoothlyConjToDiophantineFlow :
    SmoothlyConjToDiophantineFlow chart.V D.collarTorus := by
  obtain ⟨θ_of_t, τ, hθ_cd, hτ_cd, hθ_0, hθ_ode, hθ_per, hτ_props, hθ_ret, hθ_bij⟩ :=
    D.exists_torus_time_param
  let E : ℝ × ℝ → Euc n := fun p =>
    chart.Ψ (θ_of_t p) (D.φ_torus (θ_of_t p) p.2) (D.r_torus (θ_of_t p) p.2)
  have hE_cd : ContDiff ℝ ∞ E := by
    have hφ := D.φ_torus_r_torus_smooth.1.comp (hθ_cd.prodMk contDiff_snd)
    have hr := D.φ_torus_r_torus_smooth.2.comp (hθ_cd.prodMk contDiff_snd)
    exact chart.hΨ_smooth.comp_contDiff (hθ_cd.prodMk (hφ.prodMk hr)) fun p =>
      ⟨(D.r_torus_bounds _ _).2.2.1, (D.r_torus_bounds _ _).2.2.2⟩
  have hE_ode : ∀ t u, HasDerivAt (fun s => E (s, u)) (chart.V (E (t, u))) t := by
    intro t u
    have hθ_d := hθ_ode t u
    set θt := θ_of_t (t, u)
    have ⟨hdφ_θ, hdr_θ⟩ := D.φ_torus_r_torus_ode θt u
    have hdφ : HasDerivAt (fun s => D.φ_torus (θ_of_t (s, u)) u)
        (chart.W_speed θt (D.φ_torus θt u) (D.r_torus θt u) *
          chart.F_φ θt (D.φ_torus θt u) (D.r_torus θt u)) t := by
      have hc := hdφ_θ.scomp t hθ_d
      change HasDerivAt (fun s => D.φ_torus (θ_of_t (s, u)) u) _ t at hc
      exact hc.congr_deriv (by dsimp only [w_torus]; ring)
    have hdr : HasDerivAt (fun s => D.r_torus (θ_of_t (s, u)) u)
        (chart.W_speed θt (D.φ_torus θt u) (D.r_torus θt u) *
          chart.F_r θt (D.φ_torus θt u) (D.r_torus θt u)) t := by
      have hc := hdr_θ.scomp t hθ_d
      change HasDerivAt (fun s => D.r_torus (θ_of_t (s, u)) u) _ t at hc
      exact hc.congr_deriv (by dsimp only [w_torus]; ring)
    exact chart.hode (D.r_torus_bounds θt u).2.2.1 (D.r_torus_bounds θt u).2.2.2 hθ_d hdφ hdr
  have hE_per : ∀ t u, E (t, u + 1) = E (t, u) := by
    intro t u
    dsimp only [E]
    rw [hθ_per t u, (D.φ_torus_r_torus_equiv_u _ _).1,
      (D.φ_torus_r_torus_equiv_u _ _).2, (chart.hΨ_per _ _ _).2]
  have hE_ret : ∀ t u, E (t + τ u, u) = E (t, u + D.α) := by
    intro t u
    dsimp only [E]
    rw [hθ_ret t u, (D.φ_torus_r_torus_shift_θ _ _).1, (D.φ_torus_r_torus_shift_θ _ _).2,
      (chart.hΨ_per _ _ _).1]
  have hE_range : Set.range E = D.collarTorus.carrier := by
    rw [D.collarTorus_carrier_eq]
    ext q
    simp only [Set.mem_range, Prod.exists, E]
    constructor
    · rintro ⟨t, u, rfl⟩; exact ⟨θ_of_t (t, u), u, rfl⟩
    · rintro ⟨θ, u, rfl⟩
      obtain ⟨t, ht⟩ := (hθ_bij u).2 θ
      dsimp only at ht
      exact ⟨t, u, by rw [ht]⟩
  have hE_imm : ∀ p : ℝ × ℝ, Function.Injective (fderiv ℝ E p) := by
    intro p
    let Φ_param : ℝ × ℝ → Euc 2 := fun q =>
      WithLp.toLp 2 ![θ_of_t q / (2 * Real.pi), D.φ_torus (θ_of_t q) q.2 / (2 * Real.pi)]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hE_fac : E = D.collarTorus.param ∘ Φ_param := by
      ext q
      simp only [Function.comp_def, collarTorus, chart.hmkTorus_param, Φ_param,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi_pos.ne',
        ← D.r_torus_eq_collarGraphR, E]
    have hΦp_cd : ContDiff ℝ ∞ Φ_param := by
      have h1 := hθ_cd.div_const (2 * Real.pi)
      have h2 := (D.φ_torus_r_torus_smooth.1.comp (hθ_cd.prodMk contDiff_snd)).div_const (2 * Real.pi)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i <;> [exact h1; exact h2])
    rw [hE_fac, fderiv_comp p (D.collarTorus.smooth.differentiable (by simp) _)
      (hΦp_cd.differentiable (by simp) p)]
    refine (D.collarTorus.immersion (Φ_param p)).comp ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨dt, du⟩ hzero
    have hline1 : HasDerivAt (fun s : ℝ => p.1 + s * dt) dt 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add p.1
    have hline2 : HasDerivAt (fun s : ℝ => p.2 + s * du) du 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const du).const_add p.2
    have hline : HasDerivAt (fun s : ℝ => (p.1 + s * dt, p.2 + s * du)) (dt, du) 0 :=
      hline1.prodMk hline2
    have hΦp_at : HasFDerivAt Φ_param (fderiv ℝ Φ_param p) (p.1 + 0 * dt, p.2 + 0 * du) := by
      simpa using (hΦp_cd.differentiable (by simp) p).hasFDerivAt
    have hd_Φp : HasDerivAt (fun s => Φ_param (p.1 + s * dt, p.2 + s * du)) 0 0 := by
      have hc := hΦp_at.comp_hasDerivAt 0 hline
      change (fderiv ℝ Φ_param p) (dt, du) = 0 at hzero
      rw [hzero] at hc
      simpa [Function.comp_def] using hc
    have hd_θ_zero : HasDerivAt (fun s => θ_of_t (p.1 + s * dt, p.2 + s * du)) 0 0 := by
      have h0 := ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_Φp).const_mul (2 * Real.pi)
      have hfun : (fun s => 2 * Real.pi * (Φ_param (p.1 + s * dt, p.2 + s * du)).ofLp 0) =
          fun s => θ_of_t (p.1 + s * dt, p.2 + s * du) := by
        ext s; simp [Φ_param, mul_div_cancel₀ _ h2pi_pos.ne']
      simpa [Function.comp_def, hfun] using h0
    have hd_φ_zero : HasDerivAt (fun s => D.φ_torus (θ_of_t (p.1 + s * dt, p.2 + s * du)) (p.2 + s * du)) 0 0 := by
      have h1 := ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd_Φp).const_mul (2 * Real.pi)
      have hfun : (fun s => 2 * Real.pi * (Φ_param (p.1 + s * dt, p.2 + s * du)).ofLp 1) =
          fun s => D.φ_torus (θ_of_t (p.1 + s * dt, p.2 + s * du)) (p.2 + s * du) := by
        ext s; simp [Φ_param, mul_div_cancel₀ _ h2pi_pos.ne']
      simpa [Function.comp_def, hfun] using h1
    have hd_φ_chain : HasDerivAt (fun s => D.φ_torus (θ_of_t (p.1 + s * dt, p.2 + s * du)) (p.2 + s * du))
        (deriv (fun u => D.φ_torus (θ_of_t p) u) p.2 * du) 0 := by
      have hpair : HasDerivAt (fun s => (θ_of_t (p.1 + s * dt, p.2 + s * du), p.2 + s * du))
          (0, du) 0 := hd_θ_zero.prodMk hline2
      have hφ_at : HasFDerivAt (fun q : ℝ × ℝ => D.φ_torus q.1 q.2)
          (fderiv ℝ (fun q : ℝ × ℝ => D.φ_torus q.1 q.2) (θ_of_t p, p.2))
          (θ_of_t (p.1 + 0 * dt, p.2 + 0 * du), p.2 + 0 * du) := by
        simpa using (D.φ_torus_r_torus_smooth.1.differentiable (by simp) (θ_of_t p, p.2)).hasFDerivAt
      have hc := hφ_at.comp_hasDerivAt 0 hpair
      have hval : fderiv ℝ (fun q : ℝ × ℝ => D.φ_torus q.1 q.2) (θ_of_t p, p.2) (0, du) =
          deriv (fun u => D.φ_torus (θ_of_t p) u) p.2 * du := by
        have hvec : ((0 : ℝ), du) = du • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        rw [hvec, map_smul, smul_eq_mul, mul_comm]
        congr 1
        have hl : HasDerivAt (fun u : ℝ => (θ_of_t p, u)) (0, 1) p.2 :=
          (hasDerivAt_const p.2 (θ_of_t p)).prodMk (hasDerivAt_id p.2)
        exact ((D.φ_torus_r_torus_smooth.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ hl).deriv.symm
      rw [hval] at hc
      simpa [Function.comp_def] using hc
    have hprod0 := hd_φ_chain.unique hd_φ_zero
    have hdu0 : du = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (D.φ_torus_deriv_u_pos (θ_of_t p) p.2).ne'
    have hdt0 : dt = 0 := by
      rw [hdu0] at hd_θ_zero
      simp only [mul_zero, add_zero] at hd_θ_zero
      have hl : HasDerivAt (fun s : ℝ => p.1 + s * dt) dt 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add p.1
      have hθ_at : HasDerivAt (fun s => θ_of_t (s, p.2)) (D.w_torus (θ_of_t p, p.2)) (p.1 + 0 * dt) := by
        simpa using hθ_ode p.1 p.2
      have hc : HasDerivAt (fun s => θ_of_t (p.1 + s * dt, p.2)) (D.w_torus (θ_of_t p, p.2) * dt) 0 := by
        simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) hθ_at hl
      have hw0 := hc.unique hd_θ_zero
      have hw_pos : 0 < D.w_torus (θ_of_t p, p.2) :=
        chart.hW_pos _ _ _ (D.r_torus_bounds _ _).2.2.1 (D.r_torus_bounds _ _).2.2.2
      exact (mul_eq_zero.mp hw0).resolve_left hw_pos.ne'
    exact Prod.ext hdt0 hdu0
  have hE_inj : ∀ t₁ u₁ t₂ u₂ : ℝ, 0 ≤ t₁ → t₁ < τ u₁ → 0 ≤ t₂ → t₂ < τ u₂ →
      E (t₁, u₁) = E (t₂, u₂) → t₁ = t₂ ∧ ∃ m : ℤ, u₁ - u₂ = (m : ℝ) := by
    intro t₁ u₁ t₂ u₂ ht1_lo ht1_hi ht2_lo ht2_hi hEq
    have hθ1_lo : 0 ≤ θ_of_t (t₁, u₁) := by rw [← hθ_0 u₁]; exact (hθ_bij u₁).1.monotone ht1_lo
    have hθ1_hi : θ_of_t (t₁, u₁) < 2 * Real.pi := by
      rw [← (hτ_props u₁).2.2]; exact (hθ_bij u₁).1 ht1_hi
    have hθ2_lo : 0 ≤ θ_of_t (t₂, u₂) := by rw [← hθ_0 u₂]; exact (hθ_bij u₂).1.monotone ht2_lo
    have hθ2_hi : θ_of_t (t₂, u₂) < 2 * Real.pi := by
      rw [← (hτ_props u₂).2.2]; exact (hθ_bij u₂).1 ht2_hi
    obtain ⟨_, k₁, k₂, hk₁, hk₂⟩ := chart.hΨ_inj _ _ _ _ _ _
      (D.r_torus_bounds _ _).2.2.1 (D.r_torus_bounds _ _).2.2.2
      (D.r_torus_bounds _ _).2.2.1 (D.r_torus_bounds _ _).2.2.2 hEq
    have hk1_zero : k₁ = 0 := by
      have hpi := Real.pi_pos
      have h1 : (-1 : ℝ) < (k₁ : ℝ) := by nlinarith
      have h2 : (k₁ : ℝ) < 1 := by nlinarith
      have h1' : (-1 : ℤ) < k₁ := by exact_mod_cast h1
      have h2' : k₁ < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hθ_eq : θ_of_t (t₁, u₁) = θ_of_t (t₂, u₂) := by rw [hk₁, hk1_zero]; simp
    rw [hθ_eq] at hk₂
    have hφ_shift_all : ∀ k : ℤ, D.φ_torus (θ_of_t (t₂, u₂)) (u₂ + (k : ℝ)) =
        D.φ_torus (θ_of_t (t₂, u₂)) u₂ + 2 * Real.pi * (k : ℝ) := by
      intro k
      have hsub : ∀ y : ℝ, D.φ_torus (θ_of_t (t₂, u₂)) (y - 1) =
          D.φ_torus (θ_of_t (t₂, u₂)) y - 2 * Real.pi := fun y => by
        have := (D.φ_torus_r_torus_equiv_u (θ_of_t (t₂, u₂)) (y - 1)).1
        rw [sub_add_cancel] at this; linarith
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · induction m with
        | zero => simp
        | succ m ih =>
          rw [show u₂ + (((m + 1 : ℕ) : ℤ) : ℝ) = (u₂ + ((m : ℤ) : ℝ)) + 1 by push_cast; ring,
            (D.φ_torus_r_torus_equiv_u _ _).1, ih]; push_cast; ring
      · induction m with
        | zero => simp
        | succ m ih =>
          rw [show u₂ + ((-(m + 1 : ℕ) : ℤ) : ℝ) = (u₂ + ((-(m : ℕ) : ℤ) : ℝ)) - 1 by push_cast; ring,
            hsub, ih]; push_cast; ring
    have hφ_shift := hφ_shift_all k₂
    rw [← hφ_shift] at hk₂
    have hu_eq : u₁ = u₂ + (k₂ : ℝ) :=
      (strictMono_of_deriv_pos fun w => D.φ_torus_deriv_u_pos (θ_of_t (t₂, u₂)) w).injective hk₂
    have hθ_per_int : θ_of_t (t₂, u₁) = θ_of_t (t₂, u₂) := by
      rw [hu_eq]
      exact periodic_add_int (f := fun u => θ_of_t (t₂, u)) (fun u => hθ_per t₂ u) u₂ k₂
    rw [← hθ_per_int] at hθ_eq
    exact ⟨(hθ_bij u₁).1.injective hθ_eq, k₂, by linarith⟩
  exact smoothlyConjToDiophantineFlow_of_return_conj D.collarTorus D.hM₀ D.hdioph
    hτ_cd (fun u => (hτ_props u).2.1) (fun u => (hτ_props u).1)
    hE_cd hE_ode hE_per hE_ret hE_range hE_imm hE_inj

/-- The suspended torus `D.collarTorus` is invariant under `chart.V`. -/
theorem collarTorus_isInvariantSet :
    IsInvariantSet chart.V M D.collarTorus.carrier := by
  obtain ⟨freq, _, e, he_carr, he_traj⟩ := D.collarTorus_smoothlyConjToDiophantineFlow
  refine ⟨fun p ⟨v, hv⟩ => hv ▸ D.collarTorus.subset_ambient v, fun p hp => ?_⟩
  rw [← he_carr] at hp
  rcases hp with ⟨θ, rfl⟩
  refine ⟨fun t => e.param (θ + t • WithLp.toLp 2 freq), by simp, fun t => ⟨?_, he_traj θ t⟩⟩
  rw [← he_carr]; exact ⟨_, rfl⟩

/-! ### 6. Local maximality (forward and backward strip contraction) -/

/-- Uniform positive speed bounds `0 < w_min ≤ W_speed ≤ w_max` on the closed collar strip
`r ∈ [1/(2N + s_hi), 1/(2N + s_lo)]`. -/
lemma collar_speed_strip_bounds :
    ∃ w_min w_max : ℝ, 0 < w_min ∧ ∀ θ φ r : ℝ,
      1 / (2 * (D.N : ℝ) + D.s_hi) ≤ r → r ≤ 1 / (2 * (D.N : ℝ) + D.s_lo) →
      w_min ≤ chart.W_speed θ φ r ∧ chart.W_speed θ φ r ≤ w_max := by
  set r_lo := 1 / (2 * (D.N : ℝ) + D.s_hi)
  set r_hi := 1 / (2 * (D.N : ℝ) + D.s_lo)
  have hr_lo_pos : 0 < r_lo := by
    have : 0 < 2 * (D.N : ℝ) + D.s_hi := by linarith [D.h2N_pos, D.hs_lo_lt, D.hs₁_lt, D.hs₂_lt]
    positivity
  have hr_le : r_lo ≤ r_hi :=
    one_div_le_one_div_of_le D.h2N_pos (by linarith [D.hs_lo_lt, D.hs₁_lt, D.hs₂_lt])
  let K : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ (Icc 0 (2 * Real.pi) ×ˢ Icc r_lo r_hi)
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(0, 0, r_lo), ⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩, ⟨le_rfl, hr_le⟩⟩
  have hK_sub : K ⊆ {p : ℝ × ℝ × ℝ | 0 < p.2.2 ∧ p.2.2 < 1 / 4} := fun p hp =>
    ⟨lt_of_lt_of_le hr_lo_pos hp.2.2.1, lt_of_le_of_lt hp.2.2.2 D.h2N_small⟩
  obtain ⟨p_min, hp_min_K, hp_min⟩ := hK_comp.exists_isMinOn hKne (chart.hW_smooth.continuousOn.mono hK_sub)
  obtain ⟨p_max, _, hp_max⟩ := hK_comp.exists_isMaxOn hKne (chart.hW_smooth.continuousOn.mono hK_sub)
  refine ⟨chart.W_speed p_min.1 p_min.2.1 p_min.2.2, chart.W_speed p_max.1 p_max.2.1 p_max.2.2,
    chart.hW_pos _ _ _ (hK_sub hp_min_K).1 (hK_sub hp_min_K).2, fun θ φ r hr1 hr2 => ?_⟩
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k₁ : ℤ := ⌊θ / (2 * Real.pi)⌋; set θ' := θ - 2 * Real.pi * (k₁ : ℝ)
  let k₂ : ℤ := ⌊φ / (2 * Real.pi)⌋; set φ' := φ - 2 * Real.pi * (k₂ : ℝ)
  have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith,
     by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith⟩
  have hφ'_mem : φ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ / (2 * Real.pi))); dsimp only [φ']; linarith,
     by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi))); dsimp only [φ']; linarith⟩
  have heq : chart.W_speed θ φ r = chart.W_speed θ' φ' r := by
    rw [show θ = θ' + 2 * Real.pi * (k₁ : ℝ) by dsimp only [θ']; ring,
      show φ = φ' + 2 * Real.pi * (k₂ : ℝ) by dsimp only [φ']; ring]
    exact chart.hW_per_int θ' φ' r k₁ k₂
  rw [heq]
  have hmemK : (θ', φ', r) ∈ K := ⟨hθ'_mem, hφ'_mem, hr1, hr2⟩
  exact ⟨hp_min hmemK, hp_max hmemK⟩

/-- Shared trajectory lift inside the averaged strip: any `chart.V`-trajectory `γ` staying in `U_amb ∩ M`
with `1 / r_inv(γ t) - 2 N ∈ Icc (s₁ + δ_s) (s₂ - δ_s)` for all `t ∈ ℝ` lifts to a complete
bi-infinite orbit `(u_k, s_k)_{k : ℤ}` of the `2π`-return map in `ℝ × Icc s₁ s₂`. -/
private lemma lift_strip_trajectory_to_orbit
    {γ : ℝ → Euc n}
    (hγ_ode : ∀ t : ℝ, γ t ∈ M ∧ HasDerivAt γ (chart.V (γ t)) t)
    (hγ_U : ∀ t : ℝ, γ t ∈ chart.U_amb)
    (hγ_strip : ∀ t : ℝ, 1 / chart.r_inv (γ t) - 2 * (D.N : ℝ) ∈ Icc (D.s₁ + D.δ_s) (D.s₂ - D.δ_s)) :
    ∃ (u_seq s_seq : ℤ → ℝ),
      (∀ k : ℤ, s_seq k ∈ Icc D.s₁ D.s₂) ∧
      (∀ k : ℤ, u_seq (k + 1) = D.X_ret (u_seq k) (s_seq k) ∧
        s_seq (k + 1) = D.S_ret (u_seq k) (s_seq k)) ∧
      (∀ k : ℤ, u_seq (k - 1) = D.X_bwd (u_seq k) (s_seq k) ∧
        s_seq (k - 1) = D.S_bwd (u_seq k) (s_seq k)) ∧
      (∃ t₀ : ℝ, γ t₀ = chart.Ψ 0 (D.φ_full 0 (u_seq 0) (s_seq 0)) (D.r_full 0 (u_seq 0) (s_seq 0))) := by
  obtain ⟨w_min, w_max, hw_min_pos, hw_bd⟩ := D.collar_speed_strip_bounds
  -- Single-step `θ`-time trajectory on `θ ∈ [-2π, 2π]` starting at `θ = 0` from any `(u, s) ∈ ℝ × Icc s₁ s₂`:
  have hpush_step : ∀ (u s : ℝ), s ∈ Icc D.s₁ D.s₂ →
      ∃ (τ_pos τ_neg : ℝ) (θ_t : ℝ → ℝ),
        0 < τ_pos ∧ τ_neg < 0 ∧ θ_t 0 = 0 ∧ θ_t τ_pos = 2 * Real.pi ∧ θ_t τ_neg = -(2 * Real.pi) ∧
        (∀ τ ∈ Icc 0 τ_pos, θ_t τ ∈ Icc 0 (2 * Real.pi) ∧
          HasDerivAt (fun a => chart.Ψ (θ_t a) (D.φ_full (θ_t a) u s) (D.r_full (θ_t a) u s))
            (chart.V (chart.Ψ (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s))) τ) ∧
        (∀ τ ∈ Icc τ_neg 0, θ_t τ ∈ Icc (-(2 * Real.pi)) 0 ∧
          HasDerivAt (fun a => chart.Ψ (θ_t a) (D.φ_full (θ_t a) u s) (D.r_full (θ_t a) u s))
            (chart.V (chart.Ψ (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s))) τ) := by
    intro u s hs
    have hmem_s : s ∈ Ioo D.s_lo D.s_hi :=
      ⟨lt_of_lt_of_le D.hs_lo_lt hs.1, lt_of_le_of_lt hs.2 D.hs₂_lt⟩
    let clamp : ℝ → ℝ := fun θ => max (-(2 * Real.pi)) (min (2 * Real.pi) θ)
    have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    have hclamp_bd : ∀ θ : ℝ, |clamp θ| ≤ 2 * Real.pi := fun θ =>
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
    have hclamp_lt : ∀ θ : ℝ, clamp θ ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) := fun θ =>
      ⟨by linarith [(abs_le.mp (hclamp_bd θ)).1, Real.pi_pos],
       by linarith [(abs_le.mp (hclamp_bd θ)).2, Real.pi_pos]⟩
    have hclamp_le3 : ∀ θ : ℝ, |clamp θ| ≤ 3 * Real.pi := fun θ =>
      (hclamp_bd θ).trans (by linarith [Real.pi_pos])
    have hclamp_eq : ∀ θ ∈ Icc (-(2 * Real.pi)) (2 * Real.pi), clamp θ = θ := fun θ hθ => by
      dsimp only [clamp]; rw [min_eq_right hθ.2, max_eq_right hθ.1]
    let w_cl : ℝ → ℝ := fun θ =>
      chart.W_speed (clamp θ) (D.φ_full (clamp θ) u s) (D.r_full (clamp θ) u s)
    have hw_cont : Continuous w_cl := by
      have hbase : Continuous (fun θ : ℝ => (clamp θ, 2 * Real.pi * u, s)) :=
        hclamp_cont.prodMk (continuous_const.prodMk continuous_const)
      have hx : Continuous (fun θ => D.x_sol (clamp θ) (2 * Real.pi * u) s) :=
        D.hx_sol_smooth.continuousOn.comp_continuous hbase fun θ => ⟨hclamp_lt θ, hmem_s⟩
      have hsc : Continuous (fun θ => D.s_sol (clamp θ) (2 * Real.pi * u) s) :=
        D.hs_sol_smooth.continuousOn.comp_continuous hbase fun θ => ⟨hclamp_lt θ, hmem_s⟩
      have hφc : Continuous (fun θ => D.φ_full (clamp θ) u s) :=
        hx.add (D.hΔφ_smooth.continuousOn.comp_continuous (hclamp_cont.prodMk (hx.prodMk hsc))
          fun θ => D.hsol_mem (clamp θ) _ _ (hclamp_le3 θ) hs)
      have hrc : Continuous (fun θ => D.r_full (clamp θ) u s) :=
        continuous_const.div ((continuous_const.add hsc).add
          (D.hΔs_smooth.continuousOn.comp_continuous (hclamp_cont.prodMk (hx.prodMk hsc))
            fun θ => D.hsol_mem (clamp θ) _ _ (hclamp_le3 θ) hs)) fun θ => by
          have h1 := (D.hΔs_in_ioo (θ := clamp θ) (x := D.x_sol (clamp θ) (2 * Real.pi * u) s)
            (D.hsol_mem_inner (clamp θ) (2 * Real.pi * u) s (hclamp_le3 θ) hs)).1
          linarith [D.h2N_pos]
      exact chart.hW_smooth.continuousOn.comp_continuous (hclamp_cont.prodMk (hφc.prodMk hrc))
        fun θ => ⟨(D.r_full_bounds (hclamp_le3 θ) hs).2.2.1, (D.r_full_bounds (hclamp_le3 θ) hs).2.2.2⟩
    let m : Euc 1 → ℝ := fun x => w_cl (x.ofLp 0)
    let γ₀ : ℝ → Euc 1 := fun a => WithLp.toLp 2 ![a]
    obtain ⟨θ_t, hθ0, hθ_d, _, _⟩ := exists_timeReparam_traj (m := m) (γ := γ₀) hw_min_pos hw_cont
      (fun a => hw_bd (clamp a) (D.φ_full (clamp a) u s) (D.r_full (clamp a) u s)
        (D.r_full_bounds (hclamp_le3 a) hs).1.le (D.r_full_bounds (hclamp_le3 a) hs).2.1.le)
    have hθ_d' : ∀ τ : ℝ, HasDerivAt θ_t (w_cl (θ_t τ)) τ := fun τ =>
      (hθ_d τ).congr_deriv (by simp [m, γ₀])
    have hθ_mono : StrictMono θ_t := strictMono_of_deriv_pos fun τ => by
      rw [(hθ_d' τ).deriv]
      exact lt_of_lt_of_le hw_min_pos
        (hw_bd _ _ _ (D.r_full_bounds (hclamp_le3 _) hs).1.le (D.r_full_bounds (hclamp_le3 _) hs).2.1.le).1
    have hθ_surj : Function.Surjective θ_t := by
      intro y
      have hcont : Continuous θ_t := continuous_iff_continuousAt.mpr fun t => (hθ_d' t).continuousAt
      have hdiff : Differentiable ℝ θ_t := fun t => (hθ_d' t).differentiableAt
      have hgrow : ∀ a b : ℝ, a ≤ b → w_min * (b - a) ≤ θ_t b - θ_t a := by
        intro a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope θ_t hlt hcont.continuousOn hdiff.differentiableOn
          have h1 : w_min ≤ deriv θ_t ξ := by
            rw [(hθ_d' ξ).deriv]
            exact (hw_bd _ _ _ (D.r_full_bounds (hclamp_le3 _) hs).1.le (D.r_full_bounds (hclamp_le3 _) hs).2.1.le).1
          rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
      set R := (|y| + 1) / w_min
      have hR : 0 ≤ R := by positivity
      have hlo : θ_t (-R) ≤ y := by
        have h1 := hgrow (-R) 0 (by linarith); rw [hθ0] at h1
        have h2 : w_min * (0 - -R) = |y| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
        rw [h2] at h1; linarith [neg_abs_le y]
      have hhi : y ≤ θ_t R := by
        have h1 := hgrow 0 R hR; rw [hθ0] at h1
        have h2 : w_min * (R - 0) = |y| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
        rw [h2] at h1; linarith [le_abs_self y]
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨t, ht⟩
    obtain ⟨τ_pos, hτ_pos⟩ := hθ_surj (2 * Real.pi)
    obtain ⟨τ_neg, hτ_neg⟩ := hθ_surj (-(2 * Real.pi))
    have hτ_pos_gt : 0 < τ_pos := by
      by_contra hle; push Not at hle
      have := hθ_mono.monotone hle; rw [hθ0, hτ_pos] at this; linarith [Real.pi_pos]
    have hτ_neg_lt : τ_neg < 0 := by
      by_contra hge; push Not at hge
      have := hθ_mono.monotone hge; rw [hθ0, hτ_neg] at this; linarith [Real.pi_pos]
    have hode_in : ∀ τ : ℝ, θ_t τ ∈ Icc (-(2 * Real.pi)) (2 * Real.pi) →
        HasDerivAt (fun a => chart.Ψ (θ_t a) (D.φ_full (θ_t a) u s) (D.r_full (θ_t a) u s))
          (chart.V (chart.Ψ (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s))) τ := by
      intro τ hθτ
      have hθ3 : |θ_t τ| ≤ 3 * Real.pi := abs_le.mpr ⟨by linarith [hθτ.1, Real.pi_pos], by linarith [hθτ.2, Real.pi_pos]⟩
      have hθ_d_τ : HasDerivAt θ_t (chart.W_speed (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s)) τ := by
        have h := hθ_d' τ; dsimp only [w_cl] at h; rwa [hclamp_eq (θ_t τ) hθτ] at h
      have ⟨hdx, hds⟩ := D.hsol_ode (2 * Real.pi * u) s hs (θ_t τ) hθ3
      have ⟨hdφ_θ, hdr_θ⟩ := D.hpush_ode (x := fun a => D.x_sol a (2 * Real.pi * u) s)
        (s := fun a => D.s_sol a (2 * Real.pi * u) s) (D.hsol_mem (θ_t τ) _ _ hθ3 hs) hdx hds
      have hdφ : HasDerivAt (fun a => D.φ_full (θ_t a) u s)
          (chart.W_speed (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s) *
            chart.F_φ (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s)) τ :=
        (hdφ_θ.scomp τ hθ_d_τ).congr_deriv (by dsimp only [φ_full, r_full]; ring)
      have hdr : HasDerivAt (fun a => D.r_full (θ_t a) u s)
          (chart.W_speed (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s) *
            chart.F_r (θ_t τ) (D.φ_full (θ_t τ) u s) (D.r_full (θ_t τ) u s)) τ :=
        (hdr_θ.scomp τ hθ_d_τ).congr_deriv (by dsimp only [φ_full, r_full]; ring)
      exact chart.hode (D.r_full_bounds hθ3 hs).2.2.1 (D.r_full_bounds hθ3 hs).2.2.2 hθ_d_τ hdφ hdr
    refine ⟨τ_pos, τ_neg, θ_t, hτ_pos_gt, hτ_neg_lt, hθ0, hτ_pos, hτ_neg, ?_, ?_⟩
    · intro τ hτ
      have hmem : θ_t τ ∈ Icc 0 (2 * Real.pi) :=
        ⟨by rw [← hθ0]; exact hθ_mono.monotone hτ.1, by rw [← hτ_pos]; exact hθ_mono.monotone hτ.2⟩
      exact ⟨hmem, hode_in τ ⟨by linarith [hmem.1, Real.pi_pos], hmem.2⟩⟩
    · intro τ hτ
      have hmem : θ_t τ ∈ Icc (-(2 * Real.pi)) 0 :=
        ⟨by rw [← hτ_neg]; exact hθ_mono.monotone hτ.1, by rw [← hθ0]; exact hθ_mono.monotone hτ.2⟩
      exact ⟨hmem, hode_in τ ⟨hmem.1, by linarith [hmem.2, Real.pi_pos]⟩⟩
  have hV_eq_fderiv : ∀ θ φ r : ℝ, 0 < r → r < 1 / 4 →
      chart.V (chart.Ψ θ φ r) =
        fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ, φ, r)
          (chart.W_speed θ φ r, chart.W_speed θ φ r * chart.F_φ θ φ r,
            chart.W_speed θ φ r * chart.F_r θ φ r) := by
    intro θ φ r hr0 hr1
    set w := chart.W_speed θ φ r
    set a := w * chart.F_φ θ φ r
    set b := w * chart.F_r θ φ r
    have h1 : HasDerivAt (fun s : ℝ => θ + s * w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add θ
    have h2 : HasDerivAt (fun s : ℝ => φ + s * a) a 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add φ
    have h3 : HasDerivAt (fun s : ℝ => r + s * b) b 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add r
    have hode := chart.hode (θ := fun s => θ + s * w) (φ := fun s => φ + s * a)
      (r := fun s => r + s * b) (t := 0) (by simpa using hr0) (by simpa using hr1)
      (by simpa [w] using h1) (by simpa [w, a] using h2) (by simpa [w, b] using h3)
    have hopen : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ q.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hdiff := (chart.hΨ_smooth.differentiableOn (by simp) (θ, φ, r) ⟨hr0, hr1⟩).differentiableAt
      (hopen.mem_nhds ⟨hr0, hr1⟩)
    have hfd_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ, φ, r))
        (θ + 0 * w, φ + 0 * a, r + 0 * b) := by simpa using hdiff.hasFDerivAt
    have hprod : HasDerivAt (fun s : ℝ => (θ + s * w, φ + s * a, r + s * b)) (w, a, b) 0 :=
      h1.prodMk (h2.prodMk h3)
    have hc : HasDerivAt (fun s => chart.Ψ (θ + s * w) (φ + s * a) (r + s * b))
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ, φ, r) (w, a, b)) 0 := by
      simpa [Function.comp_def] using hfd_at.comp_hasDerivAt 0 hprod
    have hEq := hode.unique hc
    simpa using hEq
  -- Speed along γ(t)
  let w_γ : ℝ → ℝ := fun t => chart.W_speed (chart.θ_inv (γ t)) (chart.φ_inv (γ t)) (chart.r_inv (γ t))
  let c_γ : ℝ → ℝ := fun t => Real.cos (chart.θ_inv (γ t))
  let s_γ : ℝ → ℝ := fun t => Real.sin (chart.θ_inv (γ t))
  have hc_cd : ContDiffOn ℝ ∞ (fun p => Real.cos (chart.θ_inv p)) chart.U_amb :=
    chart.hcomp_inv_smooth (F := fun q : ℝ × ℝ => Real.cos q.1) (Real.contDiff_cos.comp contDiff_fst)
      (fun θ _ => ⟨Real.cos_add_two_pi θ, rfl⟩)
  have hs_cd : ContDiffOn ℝ ∞ (fun p => Real.sin (chart.θ_inv p)) chart.U_amb :=
    chart.hcomp_inv_smooth (F := fun q : ℝ × ℝ => Real.sin q.1) (Real.contDiff_sin.comp contDiff_fst)
      (fun θ _ => ⟨Real.sin_add_two_pi θ, rfl⟩)
  have hc_deriv : ∀ t : ℝ, HasDerivAt c_γ (-s_γ t * w_γ t) t := by
    intro t
    set θ := chart.θ_inv (γ t); set φ := chart.φ_inv (γ t); set r := chart.r_inv (γ t)
    have ⟨hr0, hr1⟩ := chart.hr_inv_range (γ t) (hγ_U t)
    have hp_eq : chart.Ψ θ φ r = γ t := chart.hΨ_inv_eq (γ t) (hγ_U t) (hγ_ode t).1
    have hcd_at : DifferentiableAt ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t) :=
      (hc_cd.differentiableOn (by simp) _ (hγ_U t)).differentiableAt (chart.hU_open.mem_nhds (hγ_U t))
    have hc1 := hcd_at.hasFDerivAt.comp_hasDerivAt t (hγ_ode t).2
    -- Compute fderiv (cos ∘ θ_inv) (γ t) (V (γ t)) by differentiating s ↦ cos (θ_inv (Ψ (θ + s w, ...))) = cos (θ + s w)!
    have hV_eq := hV_eq_fderiv θ φ r hr0 hr1
    rw [hp_eq] at hV_eq
    set w := w_γ t; set a := w * chart.F_φ θ φ r; set b := w * chart.F_r θ φ r
    have hopen3 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ q.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ, φ, r) ⟨hr0, hr1⟩).differentiableAt
      (hopen3.mem_nhds ⟨hr0, hr1⟩)
    have hl1 : HasDerivAt (fun τ : ℝ => θ + τ * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add θ
    have hl2 : HasDerivAt (fun τ : ℝ => φ + τ * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add φ
    have hl3 : HasDerivAt (fun τ : ℝ => r + τ * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add r
    have hline : HasDerivAt (fun τ : ℝ => (θ + τ * w, φ + τ * a, r + τ * b)) (w, a, b) 0 :=
      hl1.prodMk (hl2.prodMk hl3)
    have hΨ_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ, φ, r))
        (θ + 0 * w, φ + 0 * a, r + 0 * b) := by simpa using hΨ_diff.hasFDerivAt
    have hd_curve : HasDerivAt (fun τ => chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b)) (chart.V (γ t)) 0 := by
      rw [hV_eq]; simpa [Function.comp_def] using hΨ_at.comp_hasDerivAt 0 hline
    have hcd_at' : HasFDerivAt (fun p => Real.cos (chart.θ_inv p))
        (fderiv ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t)) (chart.Ψ (θ + 0 * w) (φ + 0 * a) (r + 0 * b)) := by
      simpa [hp_eq] using hcd_at.hasFDerivAt
    have hd_comp : HasDerivAt (fun τ => Real.cos (chart.θ_inv (chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b))))
        (fderiv ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t) (chart.V (γ t))) 0 := by
      simpa [Function.comp_def] using hcd_at'.comp_hasDerivAt 0 hd_curve
    have hd_direct : HasDerivAt (fun τ => Real.cos (θ + τ * w)) (-Real.sin θ * w) 0 := by
      simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_cos (θ + 0 * w)) hl1
    have hev : (fun τ => Real.cos (chart.θ_inv (chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b)))) =ᶠ[𝓝 0]
        (fun τ => Real.cos (θ + τ * w)) := by
      have hcont_r : ContinuousAt (fun τ : ℝ => r + τ * b) 0 := continuous_const.add (continuous_id.mul continuous_const) |>.continuousAt
      have hr01 : r + 0 * b ∈ Ioo (0 : ℝ) (1 / 4) := by rw [zero_mul, add_zero]; exact ⟨hr0, hr1⟩
      have hev_r : ∀ᶠ τ in 𝓝 (0 : ℝ), r + τ * b ∈ Ioo (0 : ℝ) (1 / 4) :=
        hcont_r.eventually (isOpen_Ioo.mem_nhds hr01)
      filter_upwards [hev_r] with τ ⟨h1, h2⟩
      obtain ⟨k₁, _, hk₁, _⟩ := chart.hθφ_inv_Ψ (θ + τ * w) (φ + τ * a) (r + τ * b) h1 h2
      rw [hk₁]
      simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi (θ + τ * w) k₁
    have hval := (hd_comp.congr_of_eventuallyEq hev.symm).unique hd_direct
    exact hc1.congr_deriv hval
  have hs_deriv : ∀ t : ℝ, HasDerivAt s_γ (c_γ t * w_γ t) t := by
    intro t
    set θ := chart.θ_inv (γ t); set φ := chart.φ_inv (γ t); set r := chart.r_inv (γ t)
    have ⟨hr0, hr1⟩ := chart.hr_inv_range (γ t) (hγ_U t)
    have hp_eq : chart.Ψ θ φ r = γ t := chart.hΨ_inv_eq (γ t) (hγ_U t) (hγ_ode t).1
    have hcd_at : DifferentiableAt ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t) :=
      (hs_cd.differentiableOn (by simp) _ (hγ_U t)).differentiableAt (chart.hU_open.mem_nhds (hγ_U t))
    have hc1 := hcd_at.hasFDerivAt.comp_hasDerivAt t (hγ_ode t).2
    have hV_eq := hV_eq_fderiv θ φ r hr0 hr1
    rw [hp_eq] at hV_eq
    set w := w_γ t; set a := w * chart.F_φ θ φ r; set b := w * chart.F_r θ φ r
    have hopen3 : IsOpen {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ q.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ, φ, r) ⟨hr0, hr1⟩).differentiableAt
      (hopen3.mem_nhds ⟨hr0, hr1⟩)
    have hl1 : HasDerivAt (fun τ : ℝ => θ + τ * w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w).const_add θ
    have hl2 : HasDerivAt (fun τ : ℝ => φ + τ * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add φ
    have hl3 : HasDerivAt (fun τ : ℝ => r + τ * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add r
    have hline : HasDerivAt (fun τ : ℝ => (θ + τ * w, φ + τ * a, r + τ * b)) (w, a, b) 0 :=
      hl1.prodMk (hl2.prodMk hl3)
    have hΨ_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2)
        (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ, φ, r))
        (θ + 0 * w, φ + 0 * a, r + 0 * b) := by simpa using hΨ_diff.hasFDerivAt
    have hd_curve : HasDerivAt (fun τ => chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b)) (chart.V (γ t)) 0 := by
      rw [hV_eq]; simpa [Function.comp_def] using hΨ_at.comp_hasDerivAt 0 hline
    have hcd_at' : HasFDerivAt (fun p => Real.sin (chart.θ_inv p))
        (fderiv ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t)) (chart.Ψ (θ + 0 * w) (φ + 0 * a) (r + 0 * b)) := by
      simpa [hp_eq] using hcd_at.hasFDerivAt
    have hd_comp : HasDerivAt (fun τ => Real.sin (chart.θ_inv (chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b))))
        (fderiv ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t) (chart.V (γ t))) 0 := by
      simpa [Function.comp_def] using hcd_at'.comp_hasDerivAt 0 hd_curve
    have hd_direct : HasDerivAt (fun τ => Real.sin (θ + τ * w)) (Real.cos θ * w) 0 := by
      simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) (Real.hasDerivAt_sin (θ + 0 * w)) hl1
    have hev : (fun τ => Real.sin (chart.θ_inv (chart.Ψ (θ + τ * w) (φ + τ * a) (r + τ * b)))) =ᶠ[𝓝 0]
        (fun τ => Real.sin (θ + τ * w)) := by
      have hcont_r : ContinuousAt (fun τ : ℝ => r + τ * b) 0 := continuous_const.add (continuous_id.mul continuous_const) |>.continuousAt
      have hr01 : r + 0 * b ∈ Ioo (0 : ℝ) (1 / 4) := by rw [zero_mul, add_zero]; exact ⟨hr0, hr1⟩
      have hev_r : ∀ᶠ τ in 𝓝 (0 : ℝ), r + τ * b ∈ Ioo (0 : ℝ) (1 / 4) :=
        hcont_r.eventually (isOpen_Ioo.mem_nhds hr01)
      filter_upwards [hev_r] with τ ⟨h1, h2⟩
      obtain ⟨k₁, _, hk₁, _⟩ := chart.hθφ_inv_Ψ (θ + τ * w) (φ + τ * a) (r + τ * b) h1 h2
      rw [hk₁]
      simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi (θ + τ * w) k₁
    have hval := (hd_comp.congr_of_eventuallyEq hev.symm).unique hd_direct
    exact hc1.congr_deriv hval
  -- Continuity of w_γ from w_γ t = c_γ t * deriv s_γ t - s_γ t * deriv c_γ t
  have hw_γ_cont : Continuous w_γ := by
    have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ_ode t).2.continuousAt
    have hdc_cont : Continuous (fun t => fderiv ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t) (chart.V (γ t))) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((((hc_cd.continuousOn_fderiv_of_isOpen chart.hU_open (by simp)).comp_continuous hγ_cont hγ_U)).prodMk
          (chart.hV_smooth.continuous.comp hγ_cont))
    have hds_cont : Continuous (fun t => fderiv ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t) (chart.V (γ t))) :=
      isBoundedBilinearMap_apply.continuous.comp
        ((((hs_cd.continuousOn_fderiv_of_isOpen chart.hU_open (by simp)).comp_continuous hγ_cont hγ_U)).prodMk
          (chart.hV_smooth.continuous.comp hγ_cont))
    have hc_cont : Continuous c_γ := continuous_iff_continuousAt.mpr fun t => (hc_deriv t).continuousAt
    have hs_cont : Continuous s_γ := continuous_iff_continuousAt.mpr fun t => (hs_deriv t).continuousAt
    have heq : w_γ = fun t => c_γ t * (fderiv ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t) (chart.V (γ t))) -
        s_γ t * (fderiv ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t) (chart.V (γ t))) := by
      ext t
      have hcd_c := (hc_cd.differentiableOn (by simp) _ (hγ_U t)).differentiableAt (chart.hU_open.mem_nhds (hγ_U t))
      have hcd_s := (hs_cd.differentiableOn (by simp) _ (hγ_U t)).differentiableAt (chart.hU_open.mem_nhds (hγ_U t))
      have h1 : fderiv ℝ (fun p => Real.cos (chart.θ_inv p)) (γ t) (chart.V (γ t)) = -s_γ t * w_γ t :=
        (hcd_c.hasFDerivAt.comp_hasDerivAt t (hγ_ode t).2).unique (hc_deriv t)
      have h2 : fderiv ℝ (fun p => Real.sin (chart.θ_inv p)) (γ t) (chart.V (γ t)) = c_γ t * w_γ t :=
        (hcd_s.hasFDerivAt.comp_hasDerivAt t (hγ_ode t).2).unique (hs_deriv t)
      rw [h1, h2]
      have hcs : c_γ t ^ 2 + s_γ t ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      linear_combination -w_γ t * hcs
    rw [heq]
    exact (hc_cont.mul hds_cont).sub (hs_cont.mul hdc_cont)
  -- Integrate w_γ to obtain global angle θ_γ(t) with θ_γ(t) ≡ θ_inv(γ t) mod 2π and θ_γ'(t) = w_γ(t) ≥ w_min
  let θ_γ : ℝ → ℝ := fun t => chart.θ_inv (γ 0) + ∫ s in (0 : ℝ)..t, w_γ s
  have hθ_γ_deriv : ∀ t : ℝ, HasDerivAt θ_γ (w_γ t) t := fun t => by
    have h := intervalIntegral.integral_hasDerivAt_right (hw_γ_cont.intervalIntegrable 0 t)
      (hw_γ_cont.stronglyMeasurableAtFilter _ _) hw_γ_cont.continuousAt
    exact h.const_add (chart.θ_inv (γ 0))
  have hθ_γ_mod : ∀ t : ℝ, c_γ t = Real.cos (θ_γ t) ∧ s_γ t = Real.sin (θ_γ t) := by
    let F1 : ℝ → ℝ := fun t => c_γ t * Real.cos (θ_γ t) + s_γ t * Real.sin (θ_γ t)
    let F2 : ℝ → ℝ := fun t => s_γ t * Real.cos (θ_γ t) - c_γ t * Real.sin (θ_γ t)
    have hF1_d : ∀ t : ℝ, HasDerivAt F1 0 t := fun t => by
      have h := ((hc_deriv t).mul (HasDerivAt.comp t (Real.hasDerivAt_cos _) (hθ_γ_deriv t))).add
        ((hs_deriv t).mul (HasDerivAt.comp t (Real.hasDerivAt_sin _) (hθ_γ_deriv t)))
      exact h.congr_deriv (by simp only [Function.comp_apply]; ring)
    have hF2_d : ∀ t : ℝ, HasDerivAt F2 0 t := fun t => by
      have h := ((hs_deriv t).mul (HasDerivAt.comp t (Real.hasDerivAt_cos _) (hθ_γ_deriv t))).sub
        ((hc_deriv t).mul (HasDerivAt.comp t (Real.hasDerivAt_sin _) (hθ_γ_deriv t)))
      exact h.congr_deriv (by simp only [Function.comp_apply]; ring)
    have hF1_c : ∀ t : ℝ, F1 t = 1 := fun t => by
      have h := is_const_of_deriv_eq_zero (fun x => (hF1_d x).differentiableAt) (fun x => (hF1_d x).deriv) t 0
      rw [h]; simp only [F1, θ_γ, intervalIntegral.integral_same, add_zero, c_γ, s_γ]
      linear_combination Real.cos_sq_add_sin_sq (chart.θ_inv (γ 0))
    have hF2_c : ∀ t : ℝ, F2 t = 0 := fun t => by
      have h := is_const_of_deriv_eq_zero (fun x => (hF2_d x).differentiableAt) (fun x => (hF2_d x).deriv) t 0
      rw [h]; simp only [F2, θ_γ, intervalIntegral.integral_same, add_zero, c_γ, s_γ]; ring
    intro t
    have h1 := hF1_c t; have h2 := hF2_c t
    have hcs := Real.cos_sq_add_sin_sq (θ_γ t)
    exact ⟨by dsimp only [F1, F2] at h1 h2; linear_combination Real.cos (θ_γ t) * h1 - Real.sin (θ_γ t) * h2 - c_γ t * hcs,
           by dsimp only [F1, F2] at h1 h2; linear_combination Real.sin (θ_γ t) * h1 + Real.cos (θ_γ t) * h2 - s_γ t * hcs⟩
  have hw_γ_ge : ∀ t : ℝ, w_min ≤ w_γ t := by
    intro t
    have hst := hγ_strip t
    have hr0 := (chart.hr_inv_range (γ t) (hγ_U t)).1
    have hs'_mem : 1 / chart.r_inv (γ t) - 2 * (D.N : ℝ) ∈ Ioo D.s_lo D.s_hi :=
      ⟨by linarith [D.hs_lo_lt, D.hδ_s_nn, hst.1], by linarith [D.hs₂_lt, D.hδ_s_nn, hst.2]⟩
    have hr_eq : chart.r_inv (γ t) = 1 / (2 * (D.N : ℝ) + (1 / chart.r_inv (γ t) - 2 * (D.N : ℝ))) := by
      field_simp [hr0.ne']; ring
    have hrb := D.r_of_s_bounds hs'_mem
    rw [← hr_eq] at hrb
    exact (hw_bd _ _ _ hrb.1.le hrb.2.1.le).1
  -- Find t₀ ∈ ℝ with θ_γ t₀ = 0!
  have hθ_γ_surj : ∃ t₀ : ℝ, θ_γ t₀ = 0 := by
    have hcont : Continuous θ_γ := continuous_iff_continuousAt.mpr fun t => (hθ_γ_deriv t).continuousAt
    have hdiff : Differentiable ℝ θ_γ := fun t => (hθ_γ_deriv t).differentiableAt
    have hgrow : ∀ a b : ℝ, a ≤ b → w_min * (b - a) ≤ θ_γ b - θ_γ a := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope θ_γ hlt hcont.continuousOn hdiff.differentiableOn
        have h1 : w_min ≤ deriv θ_γ ξ := by rw [(hθ_γ_deriv ξ).deriv]; exact hw_γ_ge ξ
        rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
    set R := (|θ_γ 0| + 1) / w_min
    have hR : 0 ≤ R := by positivity
    have hlo : θ_γ (-R) ≤ 0 := by
      have h1 := hgrow (-R) 0 (by linarith)
      have h2 : w_min * (0 - -R) = |θ_γ 0| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
      rw [h2] at h1; linarith [le_abs_self (θ_γ 0)]
    have hhi : 0 ≤ θ_γ R := by
      have h1 := hgrow 0 R hR
      have h2 : w_min * (R - 0) = |θ_γ 0| + 1 := by dsimp only [R]; field_simp [hw_min_pos.ne']; ring
      rw [h2] at h1; linarith [neg_abs_le (θ_γ 0)]
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨t₀, ht₀⟩
  obtain ⟨t₀, ht₀⟩ := hθ_γ_surj
  -- At t₀, γ t₀ = chart.Ψ 0 (φ_inv (γ t₀)) (r_inv (γ t₀))!
  have hγt₀_sec : γ t₀ = chart.Ψ 0 (chart.φ_inv (γ t₀)) (chart.r_inv (γ t₀)) := by
    have ⟨hc, hs⟩ := hθ_γ_mod t₀
    rw [ht₀] at hc hs
    obtain ⟨k, hk⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq hc hs
    rw [zero_add] at hk
    have h1 := chart.hΨ_inv_eq (γ t₀) (hγ_U t₀) (hγ_ode t₀).1
    rw [hk] at h1
    have h2 := chart.hΨ_per_int 0 (chart.φ_inv (γ t₀)) (chart.r_inv (γ t₀)) k 0
    simp only [zero_add, Int.cast_zero, mul_zero, add_zero] at h2
    rw [h2] at h1
    exact h1.symm
  -- Invert W_avg at θ = 0 to get (x₀, s₀) ∈ ℝ × Icc s₁ s₂
  obtain ⟨⟨x₀, ⟨s₀, hs₀⟩⟩, ⟨hx₀_eq, hs₀_eq⟩, _⟩ :=
    D.existsUnique_W_avg_inv 0 (chart.φ_inv (γ t₀)) (1 / chart.r_inv (γ t₀) - 2 * (D.N : ℝ)) (hγ_strip t₀)
  have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
  set u₀ := x₀ / (2 * Real.pi)
  have h2piu₀ : 2 * Real.pi * u₀ = x₀ := mul_div_cancel₀ x₀ h2pi_ne
  have hγt₀_eq : γ t₀ = chart.Ψ 0 (D.φ_full 0 u₀ s₀) (D.r_full 0 u₀ s₀) := by
    rw [hγt₀_sec]
    have hs₀_ioo : s₀ ∈ Ioo D.s_lo D.s_hi :=
      ⟨lt_of_lt_of_le D.hs_lo_lt hs₀.1, lt_of_le_of_lt hs₀.2 D.hs₂_lt⟩
    have ⟨hzx, hzs⟩ := D.hsol_zero x₀ s₀ hs₀_ioo
    have hφ0 : D.φ_full 0 u₀ s₀ = chart.φ_inv (γ t₀) := by
      unfold φ_full; rw [h2piu₀, hzx, hzs]; exact hx₀_eq
    have hr0 : D.r_full 0 u₀ s₀ = chart.r_inv (γ t₀) := by
      unfold r_full; rw [h2piu₀, hzx, hzs, add_assoc, hs₀_eq]
      have hrpos := (chart.hr_inv_range (γ t₀) (hγ_U t₀)).1
      field_simp [hrpos.ne']; ring
    rw [hφ0, hr0]
  have h2pi_le3 : |(2 * Real.pi : ℝ)| ≤ 3 * Real.pi := by
    rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]
  have hn2pi_le3 : |(-(2 * Real.pi) : ℝ)| ≤ 3 * Real.pi := by
    rw [abs_neg]; exact h2pi_le3
  -- Single-step forward and backward propagation along γ using ONLY θ ∈ [-2π, 2π] ⊂ [-3π, 3π]!
  have hstep_fwd : ∀ (ta ua sa : ℝ), sa ∈ Icc D.s₁ D.s₂ →
      γ ta = chart.Ψ 0 (D.φ_full 0 ua sa) (D.r_full 0 ua sa) →
      D.S_ret ua sa ∈ Icc D.s₁ D.s₂ ∧
      ∃ tb : ℝ, γ tb = chart.Ψ 0 (D.φ_full 0 (D.X_ret ua sa) (D.S_ret ua sa))
        (D.r_full 0 (D.X_ret ua sa) (D.S_ret ua sa)) := by
    intro ta ua sa hsa hγa
    obtain ⟨τ_pos, _, θ_t, hτ_pos_gt, _, hθ0, hτ_pos, _, hfwd_ode, _⟩ := hpush_step ua sa hsa
    have hγ_sh : ∀ τ ∈ Icc 0 τ_pos, HasDerivAt (fun r => γ (ta + r)) (chart.V (γ (ta + τ))) τ := fun τ _ => by
      have hsh : HasDerivAt (fun r : ℝ => ta + r) 1 τ := by simpa using (hasDerivAt_id τ).const_add ta
      simpa [Function.comp_def] using (hγ_ode (ta + τ)).2.scomp τ hsh
    have hmatch := ode_unique_Icc_left isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn hτ_pos_gt.le
      (fun _ _ => trivial) (fun _ _ => trivial) hγ_sh (fun τ hτ => (hfwd_ode τ hτ).2)
      (by rw [add_zero, hθ0]; exact hγa) τ_pos ⟨hτ_pos_gt.le, le_rfl⟩
    rw [hτ_pos] at hmatch
    have hrb := D.r_full_bounds (u := ua) h2pi_le3 hsa
    have hst := hγ_strip (ta + τ_pos)
    rw [hmatch, chart.hr_inv_Ψ _ _ _ hrb.2.2.1 hrb.2.2.2] at hst
    unfold r_full at hst
    have h1div : 1 / (1 / (2 * (D.N : ℝ) + D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa +
        D.Δs (2 * Real.pi) (D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa)
          (D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa))) - 2 * (D.N : ℝ) =
        D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa +
        D.Δs (2 * Real.pi) (D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa)
          (D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa) := by rw [one_div_one_div]; ring
    rw [h1div] at hst
    have hs_mem := D.hsol_mem (2 * Real.pi) (2 * Real.pi * ua) sa h2pi_le3 hsa
    have hΔbd := abs_le.mp (D.hΔs_bd (2 * Real.pi) (D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa)
      (D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa) hs_mem)
    have hS_in : D.S_ret ua sa ∈ Icc D.s₁ D.s₂ := by
      unfold S_ret; exact ⟨by linarith [hst.1, hΔbd.2], by linarith [hst.2, hΔbd.1]⟩
    refine ⟨hS_in, ta + τ_pos, ?_⟩
    rw [hmatch]
    have hX2 : 2 * Real.pi * D.X_ret ua sa = D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa :=
      mul_div_cancel₀ _ h2pi_ne
    have hS_ioo : D.S_ret ua sa ∈ Ioo D.s_lo D.s_hi :=
      ⟨lt_of_lt_of_le D.hs_lo_lt hS_in.1, lt_of_le_of_lt hS_in.2 D.hs₂_lt⟩
    have ⟨hzx, hzs⟩ := D.hsol_zero (2 * Real.pi * D.X_ret ua sa) (D.S_ret ua sa) hS_ioo
    have hΔp := D.hΔ_per 0 (D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa)
      (D.s_sol (2 * Real.pi) (2 * Real.pi * ua) sa) hs_mem
    simp only [zero_add] at hΔp
    have hφ_eq : D.φ_full (2 * Real.pi) ua sa = D.φ_full 0 (D.X_ret ua sa) (D.S_ret ua sa) := by
      unfold φ_full; rw [hzx, hzs, hX2]; exact congrArg (D.x_sol (2 * Real.pi) (2 * Real.pi * ua) sa + ·) hΔp.1
    have hr_eq : D.r_full (2 * Real.pi) ua sa = D.r_full 0 (D.X_ret ua sa) (D.S_ret ua sa) := by
      unfold r_full; rw [hzx, hzs, hX2]; exact congrArg (fun z => 1 / (2 * (D.N : ℝ) + D.S_ret ua sa + z)) hΔp.2.2.1
    rw [hφ_eq, hr_eq]
    simpa only [zero_add] using (chart.hΨ_per 0 (D.φ_full 0 (D.X_ret ua sa) (D.S_ret ua sa))
      (D.r_full 0 (D.X_ret ua sa) (D.S_ret ua sa))).1
  have hstep_bwd : ∀ (ta ua sa : ℝ), sa ∈ Icc D.s₁ D.s₂ →
      γ ta = chart.Ψ 0 (D.φ_full 0 ua sa) (D.r_full 0 ua sa) →
      D.S_bwd ua sa ∈ Icc D.s₁ D.s₂ ∧
      ∃ tb : ℝ, γ tb = chart.Ψ 0 (D.φ_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa))
        (D.r_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa)) := by
    intro ta ua sa hsa hγa
    obtain ⟨_, τ_neg, θ_t, _, hτ_neg_lt, hθ0, _, hτ_neg, _, hbwd_ode⟩ := hpush_step ua sa hsa
    have hγ_sh : ∀ τ ∈ Icc τ_neg 0, HasDerivAt (fun r => γ (ta + r)) (chart.V (γ (ta + τ))) τ := fun τ _ => by
      have hsh : HasDerivAt (fun r : ℝ => ta + r) 1 τ := by simpa using (hasDerivAt_id τ).const_add ta
      simpa [Function.comp_def] using (hγ_ode (ta + τ)).2.scomp τ hsh
    have hmatch := ode_unique_Icc_right isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn hτ_neg_lt.le
      (fun _ _ => trivial) (fun _ _ => trivial) hγ_sh (fun τ hτ => (hbwd_ode τ hτ).2)
      (by rw [add_zero, hθ0]; exact hγa) τ_neg ⟨le_rfl, hτ_neg_lt.le⟩
    rw [hτ_neg] at hmatch
    have hrb := D.r_full_bounds (u := ua) hn2pi_le3 hsa
    have hst := hγ_strip (ta + τ_neg)
    rw [hmatch, chart.hr_inv_Ψ _ _ _ hrb.2.2.1 hrb.2.2.2] at hst
    unfold r_full at hst
    have h1div : 1 / (1 / (2 * (D.N : ℝ) + D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa +
        D.Δs (-(2 * Real.pi)) (D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa)
          (D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa))) - 2 * (D.N : ℝ) =
        D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa +
        D.Δs (-(2 * Real.pi)) (D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa)
          (D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa) := by rw [one_div_one_div]; ring
    rw [h1div] at hst
    have hs_mem := D.hsol_mem (-(2 * Real.pi)) (2 * Real.pi * ua) sa hn2pi_le3 hsa
    have hΔbd := abs_le.mp (D.hΔs_bd (-(2 * Real.pi)) (D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa)
      (D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa) hs_mem)
    have hS_in : D.S_bwd ua sa ∈ Icc D.s₁ D.s₂ := by
      unfold S_bwd; exact ⟨by linarith [hst.1, hΔbd.2], by linarith [hst.2, hΔbd.1]⟩
    refine ⟨hS_in, ta + τ_neg, ?_⟩
    rw [hmatch]
    have hX2 : 2 * Real.pi * D.X_bwd ua sa = D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa :=
      mul_div_cancel₀ _ h2pi_ne
    have hS_ioo : D.S_bwd ua sa ∈ Ioo D.s_lo D.s_hi :=
      ⟨lt_of_lt_of_le D.hs_lo_lt hS_in.1, lt_of_le_of_lt hS_in.2 D.hs₂_lt⟩
    have ⟨hzx, hzs⟩ := D.hsol_zero (2 * Real.pi * D.X_bwd ua sa) (D.S_bwd ua sa) hS_ioo
    have hΔp := D.hΔ_per (-(2 * Real.pi)) (D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa)
      (D.s_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa) hs_mem
    simp only [neg_add_cancel] at hΔp
    have hφ_eq : D.φ_full (-(2 * Real.pi)) ua sa = D.φ_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa) := by
      unfold φ_full; rw [hzx, hzs, hX2]; exact congrArg (D.x_sol (-(2 * Real.pi)) (2 * Real.pi * ua) sa + ·) hΔp.1.symm
    have hr_eq : D.r_full (-(2 * Real.pi)) ua sa = D.r_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa) := by
      unfold r_full; rw [hzx, hzs, hX2]; exact congrArg (fun z => 1 / (2 * (D.N : ℝ) + D.S_bwd ua sa + z)) hΔp.2.2.1.symm
    rw [hφ_eq, hr_eq]
    have hper := (chart.hΨ_per (-(2 * Real.pi)) (D.φ_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa))
      (D.r_full 0 (D.X_bwd ua sa) (D.S_bwd ua sa))).1
    simpa only [neg_add_cancel] using hper.symm
  -- Build forward and backward iterates on ℕ!
  let stepF : ℝ × ℝ → ℝ × ℝ := fun p => (D.X_ret p.1 p.2, D.S_ret p.1 p.2)
  let stepB : ℝ × ℝ → ℝ × ℝ := fun p => (D.X_bwd p.1 p.2, D.S_bwd p.1 p.2)
  have hfwd_all : ∀ m : ℕ, (stepF^[m] (u₀, s₀)).2 ∈ Icc D.s₁ D.s₂ ∧
      ∃ tm : ℝ, γ tm = chart.Ψ 0 (D.φ_full 0 (stepF^[m] (u₀, s₀)).1 (stepF^[m] (u₀, s₀)).2)
        (D.r_full 0 (stepF^[m] (u₀, s₀)).1 (stepF^[m] (u₀, s₀)).2) := by
    intro m
    induction m with
    | zero => exact ⟨hs₀, t₀, hγt₀_eq⟩
    | succ m ih =>
      obtain ⟨hm_s, tm, htm⟩ := ih
      rw [Function.iterate_succ_apply']
      exact hstep_fwd tm _ _ hm_s htm
  have hbwd_all : ∀ m : ℕ, (stepB^[m] (u₀, s₀)).2 ∈ Icc D.s₁ D.s₂ ∧
      ∃ tm : ℝ, γ tm = chart.Ψ 0 (D.φ_full 0 (stepB^[m] (u₀, s₀)).1 (stepB^[m] (u₀, s₀)).2)
        (D.r_full 0 (stepB^[m] (u₀, s₀)).1 (stepB^[m] (u₀, s₀)).2) := by
    intro m
    induction m with
    | zero => exact ⟨hs₀, t₀, hγt₀_eq⟩
    | succ m ih =>
      obtain ⟨hm_s, tm, htm⟩ := ih
      rw [Function.iterate_succ_apply']
      exact hstep_bwd tm _ _ hm_s htm
  -- Mutual invertibility of stepF and stepB whenever the image stays in Icc s₁ s₂ (uses ONLY |θ| ≤ 2π < 3π!)
  have hFB_inv : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂ →
      D.X_ret (D.X_bwd u s) (D.S_bwd u s) = u ∧ D.S_ret (D.X_bwd u s) (D.S_bwd u s) = s := by
    intro u s hs hsb
    have hret_m : D.s_sol (2 * Real.pi * (-1 : ℤ)) (2 * Real.pi * u) s ∈ Icc D.s₁ D.s₂ := by
      simpa [S_bwd] using hsb
    have hsh := D.hsol_shift_two_pi hs (Or.inr rfl) hret_m (θ := 2 * Real.pi) h2pi_le3 (by simp [Real.pi_pos.le])
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, add_neg_cancel] at hsh
    have ⟨hzx, hzs⟩ := D.hsol_zero (2 * Real.pi * u) s ⟨lt_of_lt_of_le D.hs_lo_lt hs.1, lt_of_le_of_lt hs.2 D.hs₂_lt⟩
    rw [hzx, hzs] at hsh
    have hXb : 2 * Real.pi * D.X_bwd u s = D.x_sol (-(2 * Real.pi)) (2 * Real.pi * u) s := mul_div_cancel₀ _ h2pi_ne
    unfold X_ret S_ret S_bwd
    rw [hXb, ← hsh.1, ← hsh.2]
    exact ⟨mul_div_cancel_left₀ u h2pi_ne, rfl⟩
  have hBF_inv : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂ →
      D.X_bwd (D.X_ret u s) (D.S_ret u s) = u ∧ D.S_bwd (D.X_ret u s) (D.S_ret u s) = s := by
    intro u s hs hsf
    have hret_m : D.s_sol (2 * Real.pi * (1 : ℤ)) (2 * Real.pi * u) s ∈ Icc D.s₁ D.s₂ := by
      simpa [S_ret] using hsf
    have hsh := D.hsol_shift_two_pi hs (Or.inl rfl) hret_m (θ := -(2 * Real.pi)) hn2pi_le3 (by simp [Real.pi_pos.le])
    simp only [Int.cast_one, mul_one, neg_add_cancel] at hsh
    have ⟨hzx, hzs⟩ := D.hsol_zero (2 * Real.pi * u) s ⟨lt_of_lt_of_le D.hs_lo_lt hs.1, lt_of_le_of_lt hs.2 D.hs₂_lt⟩
    rw [hzx, hzs] at hsh
    have hXf : 2 * Real.pi * D.X_ret u s = D.x_sol (2 * Real.pi) (2 * Real.pi * u) s := mul_div_cancel₀ _ h2pi_ne
    unfold X_bwd S_bwd S_ret
    rw [hXf, ← hsh.1, ← hsh.2]
    exact ⟨mul_div_cancel_left₀ u h2pi_ne, rfl⟩
  let u_seq : ℤ → ℝ := fun k => match k with
    | Int.ofNat m => (stepF^[m] (u₀, s₀)).1
    | Int.negSucc m => (stepB^[m + 1] (u₀, s₀)).1
  let s_seq : ℤ → ℝ := fun k => match k with
    | Int.ofNat m => (stepF^[m] (u₀, s₀)).2
    | Int.negSucc m => (stepB^[m + 1] (u₀, s₀)).2
  refine ⟨u_seq, s_seq, ?_, ?_, ?_, t₀, hγt₀_eq⟩
  · intro k; cases k with
    | ofNat m => exact (hfwd_all m).1
    | negSucc m => exact (hbwd_all (m + 1)).1
  · intro k; cases k with
    | ofNat m =>
      change (stepF^[m + 1] (u₀, s₀)).1 = _ ∧ (stepF^[m + 1] (u₀, s₀)).2 = _
      rw [Function.iterate_succ_apply']; exact ⟨rfl, rfl⟩
    | negSucc m =>
      cases m with
      | zero =>
        change u₀ = D.X_ret (D.X_bwd u₀ s₀) (D.S_bwd u₀ s₀) ∧ s₀ = D.S_ret (D.X_bwd u₀ s₀) (D.S_bwd u₀ s₀)
        have h := hFB_inv u₀ s₀ hs₀ (hbwd_all 1).1
        exact ⟨h.1.symm, h.2.symm⟩
      | succ m =>
        have hk1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
        rw [hk1]
        change (stepB^[m + 1] (u₀, s₀)).1 = D.X_ret (stepB^[m + 2] (u₀, s₀)).1 (stepB^[m + 2] (u₀, s₀)).2 ∧
          (stepB^[m + 1] (u₀, s₀)).2 = D.S_ret (stepB^[m + 2] (u₀, s₀)).1 (stepB^[m + 2] (u₀, s₀)).2
        rw [Function.iterate_succ_apply' stepB (m + 1)]
        have h := hFB_inv (stepB^[m + 1] (u₀, s₀)).1 (stepB^[m + 1] (u₀, s₀)).2 (hbwd_all (m + 1)).1
          (by simpa [Function.iterate_succ_apply'] using (hbwd_all (m + 2)).1)
        exact ⟨h.1.symm, h.2.symm⟩
  · intro k; cases k with
    | ofNat m =>
      cases m with
      | zero =>
        change (stepB^[1] (u₀, s₀)).1 = D.X_bwd u₀ s₀ ∧ (stepB^[1] (u₀, s₀)).2 = D.S_bwd u₀ s₀
        exact ⟨rfl, rfl⟩
      | succ m =>
        have hk1 : Int.ofNat (m + 1) - 1 = Int.ofNat m := by
          change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ); omega
        rw [hk1]
        change (stepF^[m] (u₀, s₀)).1 = D.X_bwd (stepF^[m + 1] (u₀, s₀)).1 (stepF^[m + 1] (u₀, s₀)).2 ∧
          (stepF^[m] (u₀, s₀)).2 = D.S_bwd (stepF^[m + 1] (u₀, s₀)).1 (stepF^[m + 1] (u₀, s₀)).2
        rw [Function.iterate_succ_apply' stepF m]
        have h := hBF_inv (stepF^[m] (u₀, s₀)).1 (stepF^[m] (u₀, s₀)).2 (hfwd_all m).1
          (by simpa [Function.iterate_succ_apply'] using (hfwd_all (m + 1)).1)
        exact ⟨h.1.symm, h.2.symm⟩
    | negSucc m =>
      have hk1 : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
      rw [hk1]
      change (stepB^[m + 2] (u₀, s₀)).1 = _ ∧ (stepB^[m + 2] (u₀, s₀)).2 = _
      rw [Function.iterate_succ_apply']; exact ⟨rfl, rfl⟩

/-- Open neighborhood helper: there exists `ε > 0` such that any `p ∈ M` within `ε` of
`D.collarTorus.carrier` lies in `chart.U_amb` with `1 / r_inv p - 2N ∈ Icc (s₁ + δ_s) (s₂ - δ_s)`. -/
private lemma exists_eps_strip_nhds :
    ∃ ε > (0 : ℝ), ∀ p : Euc n, Metric.infDist p D.collarTorus.carrier < ε →
      p ∈ chart.U_amb ∧ 1 / chart.r_inv p - 2 * (D.N : ℝ) ∈ Icc (D.s₁ + D.δ_s) (D.s₂ - D.δ_s) := by
  let W : Set (Euc n) := {p ∈ chart.U_amb |
    D.s₁ + D.δ_s < 1 / chart.r_inv p - 2 * (D.N : ℝ) ∧
    1 / chart.r_inv p - 2 * (D.N : ℝ) < D.s₂ - D.δ_s}
  have hW_open : IsOpen W := by
    have hcont : ContinuousOn (fun p => 1 / chart.r_inv p - 2 * (D.N : ℝ)) chart.U_amb :=
      (continuousOn_const.div chart.hr_inv_smooth.continuousOn fun p hp =>
        (chart.hr_inv_range p hp).1.ne').sub continuousOn_const
    have hW_eq : W = chart.U_amb ∩ (fun p => 1 / chart.r_inv p - 2 * (D.N : ℝ)) ⁻¹'
        Ioo (D.s₁ + D.δ_s) (D.s₂ - D.δ_s) := by
      ext p; simp [W, Set.mem_Ioo]; tauto
    rw [hW_eq]
    exact hcont.isOpen_inter_preimage chart.hU_open isOpen_Ioo
  have hK_sub : D.collarTorus.carrier ⊆ W := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    rw [D.collarTorus_carrier_eq]
    rintro _ ⟨⟨θ, u⟩, rfl⟩
    have hr_bd := D.r_torus_bounds θ u
    refine ⟨chart.hΨ_in_U θ _ _ hr_bd.2.2.1 hr_bd.2.2.2, ?_⟩
    rw [chart.hr_inv_Ψ θ _ _ hr_bd.2.2.1 hr_bd.2.2.2]
    unfold r_torus r_graph
    rw [one_div_one_div]
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋
    set θ' := θ - 2 * Real.pi * (k : ℝ)
    set w := D.H (u + (k : ℝ) * D.α)
    have hθ'_lo : 0 ≤ θ' := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
    have hθ'_hi : θ' < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ', k]; linarith
    have hθ'_le : |θ'| ≤ 3 * Real.pi := abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hrew : 2 * (D.N : ℝ) + D.s_sol θ' (2 * Real.pi * w) (D.h w) +
        D.Δs θ' (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w)) -
        2 * (D.N : ℝ) =
        D.s_sol θ' (2 * Real.pi * w) (D.h w) +
        D.Δs θ' (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w)) := by ring
    rw [hrew]
    have hslice := D.hh_slice_mem θ' w hθ'_le
    have hΔ := abs_le.mp (D.hΔs_bd θ' (D.x_sol θ' (2 * Real.pi * w) (D.h w)) (D.s_sol θ' (2 * Real.pi * w) (D.h w))
      (D.hsol_mem θ' (2 * Real.pi * w) (D.h w) hθ'_le (Ioo_subset_Icc_self (D.hh_mem w))))
    exact ⟨by linarith [hslice.1, hΔ.1], by linarith [hslice.2, hΔ.2]⟩
  have hK_comp : IsCompact D.collarTorus.carrier := D.collarTorus.isCompact_carrier
  have hKne : D.collarTorus.carrier.Nonempty := ⟨D.collarTorus.param 0, 0, rfl⟩
  have hpt : ∀ x ∈ D.collarTorus.carrier, ∃ r > (0 : ℝ), ball x (2 * r) ⊆ W := fun x hx => by
    rcases Metric.isOpen_iff.mp hW_open x (hK_sub hx) with ⟨r, hr, hsub⟩
    exact ⟨r / 2, by linarith, by simpa [mul_div_cancel₀] using hsub⟩
  have hpt_all : ∀ x : Euc n, ∃ r > (0 : ℝ), x ∈ D.collarTorus.carrier → ball x (2 * r) ⊆ W := fun x => by
    by_cases hx : x ∈ D.collarTorus.carrier
    · obtain ⟨r, hr, hs⟩ := hpt x hx; exact ⟨r, hr, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
  choose r_of hr_pos hr_sub using hpt_all
  obtain ⟨s, hsK, hs_fin, hcov⟩ := hK_comp.elim_finite_subcover_image
    (fun x _ => isOpen_ball (x := x) (ε := r_of x))
    (fun x hx => mem_biUnion hx (mem_ball_self (hr_pos x)))
  let sf : Finset (Euc n) := hs_fin.toFinset
  have hsf_ne : sf.Nonempty := by
    rcases hKne with ⟨x₀, hx₀⟩
    rcases mem_iUnion₂.mp (hcov hx₀) with ⟨z, hz, _⟩
    exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
  let ε : ℝ := sf.inf' hsf_ne r_of
  refine ⟨ε, (Finset.lt_inf'_iff hsf_ne).mpr fun z _ => hr_pos z, fun p hp => ?_⟩
  obtain ⟨x, hxK, hxdist⟩ := hK_comp.exists_infDist_eq_dist hKne p
  rw [hxdist] at hp
  rcases mem_iUnion₂.mp (hcov hxK) with ⟨z, hzs, hxz⟩
  have hεz : ε ≤ r_of z := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hzs)
  have hpz : p ∈ ball z (2 * r_of z) := by
    rw [mem_ball]; linarith [dist_triangle p x z, mem_ball.mp hxz]
  have hpW := hr_sub z (hsK hzs) hpz
  exact ⟨hpW.1, Ioo_subset_Icc_self hpW.2⟩

/-- **Local Maximality (Forward Contraction Case):**
If the forward `2π`-return map `(X_ret, S_ret)` contracts the strip `ℝ × Icc s₁ s₂` toward `h`
with factor `q ∈ (0, 1)`, then `D.collarTorus.carrier` is locally maximal for `chart.V` in `M`. -/
theorem collarTorus_isLocallyMaximal_of_fwd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr : ∀ u s, s ∈ Icc D.s₁ D.s₂ →
      |D.S_ret u s - D.h (D.X_ret u s)| ≤ q * |s - D.h u|) :
    IsLocallyMaximal chart.V M D.collarTorus.carrier := by
  obtain ⟨ε, hε, hnhds⟩ := D.exists_eps_strip_nhds
  refine ⟨ε, hε, fun γ hγ_ode hγ_near t => ?_⟩
  obtain ⟨u_seq, s_seq, hs_mem, hfwd, _, t₀, hγt₀⟩ := D.lift_strip_trajectory_to_orbit hγ_ode
    (fun s => (hnhds (γ s) (hγ_near s)).1) (fun s => (hnhds (γ s) (hγ_near s)).2)
  have hdist0 : |s_seq 0 - D.h (u_seq 0)| = 0 := by
    have hbd : ∀ m : ℕ, |s_seq 0 - D.h (u_seq 0)| ≤ q ^ m * (D.s₂ - D.s₁) := by
      intro m
      have hstep : ∀ (k : ℤ) (j : ℕ),
          |s_seq (k + (j : ℤ)) - D.h (u_seq (k + (j : ℤ)))| ≤ q ^ j * |s_seq k - D.h (u_seq k)| := by
        intro k j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hcontr (u_seq (k + (j : ℤ))) (s_seq (k + (j : ℤ))) (hs_mem _)
          have h2 := hfwd (k + (j : ℤ))
          have hkj : k + ((j + 1 : ℕ) : ℤ) = (k + (j : ℤ)) + 1 := by omega
          rw [hkj, h2.1, h2.2]
          calc |D.S_ret (u_seq (k + (j : ℤ))) (s_seq (k + (j : ℤ))) -
                D.h (D.X_ret (u_seq (k + (j : ℤ))) (s_seq (k + (j : ℤ))))|
              ≤ q * |s_seq (k + (j : ℤ)) - D.h (u_seq (k + (j : ℤ)))| := h1
            _ ≤ q * (q ^ j * |s_seq k - D.h (u_seq k)|) := mul_le_mul_of_nonneg_left ih hq0.le
            _ = q ^ (j + 1) * |s_seq k - D.h (u_seq k)| := by rw [pow_succ']; ring
      have hm := hstep (-(m : ℤ)) m
      simp only [neg_add_cancel] at hm
      have hdiff_le : |s_seq (-(m : ℤ)) - D.h (u_seq (-(m : ℤ)))| ≤ D.s₂ - D.s₁ := by
        have h1 := hs_mem (-(m : ℤ))
        have h2 := D.hh_mem (u_seq (-(m : ℤ)))
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      exact hm.trans (mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hq0.le m))
    have htend : Tendsto (fun m : ℕ => q ^ m * (D.s₂ - D.s₁)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (D.s₂ - D.s₁)
    exact le_antisymm (ge_of_tendsto' htend hbd) (abs_nonneg _)
  have hs0_eq : s_seq 0 = D.h (u_seq 0) := sub_eq_zero.mp (abs_eq_zero.mp hdist0)
  have hγt₀_mem : γ t₀ ∈ D.collarTorus.carrier := by
    rw [hγt₀, hs0_eq, D.collarTorus_carrier_eq]
    obtain ⟨w₀, hw₀⟩ := D.H_surj (u_seq 0)
    refine ⟨(0, w₀), ?_⟩
    unfold φ_torus r_torus; simp [hw₀, φ_graph, r_graph, φ_full, r_full]
  -- Since collarTorus.carrier is invariant under chart.V, uniqueness of ODEs puts γ t ∈ carrier!
  obtain ⟨η, hη0, hη⟩ := D.collarTorus_isInvariantSet.2 (γ t₀) hγt₀_mem
  have heq : γ t = η (t - t₀) := by
    have hγ_sh : ∀ s : ℝ, HasDerivAt (fun τ => γ (t₀ + τ)) (chart.V (γ (t₀ + s))) s := fun s => by
      have hsh : HasDerivAt (fun τ : ℝ => t₀ + τ) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
      simpa [Function.comp_def] using (hγ_ode (t₀ + s)).2.scomp s hsh
    have hu := ode_unique_Icc isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn (abs_nonneg (t - t₀))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun s _ => hγ_sh s) (fun s _ => (hη s).2)
      (by rw [add_zero, hη0]) (t - t₀) ⟨neg_abs_le _, le_abs_self _⟩
    simpa [add_sub_cancel] using hu
  rw [heq]
  exact (hη (t - t₀)).1

/-- **Local Maximality (Backward Contraction Case — Repelling Band):**
If the backward `(-2π)`-return map `(X_bwd, S_bwd)` contracts the strip `ℝ × Icc s₁ s₂` toward `h`
with factor `q ∈ (0, 1)`, then `D.collarTorus.carrier` is locally maximal for `chart.V` in `M`. -/
theorem collarTorus_isLocallyMaximal_of_bwd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hcontr_bwd : ∀ u s, s ∈ Icc D.s₁ D.s₂ →
      |D.S_bwd u s - D.h (D.X_bwd u s)| ≤ q * |s - D.h u|) :
    IsLocallyMaximal chart.V M D.collarTorus.carrier := by
  obtain ⟨ε, hε, hnhds⟩ := D.exists_eps_strip_nhds
  refine ⟨ε, hε, fun γ hγ_ode hγ_near t => ?_⟩
  obtain ⟨u_seq, s_seq, hs_mem, _, hbwd, t₀, hγt₀⟩ := D.lift_strip_trajectory_to_orbit hγ_ode
    (fun s => (hnhds (γ s) (hγ_near s)).1) (fun s => (hnhds (γ s) (hγ_near s)).2)
  have hdist0 : |s_seq 0 - D.h (u_seq 0)| = 0 := by
    have hbd : ∀ m : ℕ, |s_seq 0 - D.h (u_seq 0)| ≤ q ^ m * (D.s₂ - D.s₁) := by
      intro m
      have hstep : ∀ (k : ℤ) (j : ℕ),
          |s_seq (k - (j : ℤ)) - D.h (u_seq (k - (j : ℤ)))| ≤ q ^ j * |s_seq k - D.h (u_seq k)| := by
        intro k j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hcontr_bwd (u_seq (k - (j : ℤ))) (s_seq (k - (j : ℤ))) (hs_mem _)
          have h2 := hbwd (k - (j : ℤ))
          have hkj : k - ((j + 1 : ℕ) : ℤ) = (k - (j : ℤ)) - 1 := by omega
          rw [hkj, h2.1, h2.2]
          calc |D.S_bwd (u_seq (k - (j : ℤ))) (s_seq (k - (j : ℤ))) -
                D.h (D.X_bwd (u_seq (k - (j : ℤ))) (s_seq (k - (j : ℤ))))|
              ≤ q * |s_seq (k - (j : ℤ)) - D.h (u_seq (k - (j : ℤ)))| := h1
            _ ≤ q * (q ^ j * |s_seq k - D.h (u_seq k)|) := mul_le_mul_of_nonneg_left ih hq0.le
            _ = q ^ (j + 1) * |s_seq k - D.h (u_seq k)| := by rw [pow_succ']; ring
      have hm := hstep (m : ℤ) m
      simp only [sub_self] at hm
      have hdiff_le : |s_seq (m : ℤ) - D.h (u_seq (m : ℤ))| ≤ D.s₂ - D.s₁ := by
        have h1 := hs_mem (m : ℤ)
        have h2 := D.hh_mem (u_seq (m : ℤ))
        exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      exact hm.trans (mul_le_mul_of_nonneg_left hdiff_le (pow_nonneg hq0.le m))
    have htend : Tendsto (fun m : ℕ => q ^ m * (D.s₂ - D.s₁)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (D.s₂ - D.s₁)
    exact le_antisymm (ge_of_tendsto' htend hbd) (abs_nonneg _)
  have hs0_eq : s_seq 0 = D.h (u_seq 0) := sub_eq_zero.mp (abs_eq_zero.mp hdist0)
  have hγt₀_mem : γ t₀ ∈ D.collarTorus.carrier := by
    rw [hγt₀, hs0_eq, D.collarTorus_carrier_eq]
    obtain ⟨w₀, hw₀⟩ := D.H_surj (u_seq 0)
    refine ⟨(0, w₀), ?_⟩
    unfold φ_torus r_torus; simp [hw₀, φ_graph, r_graph, φ_full, r_full]
  obtain ⟨η, hη0, hη⟩ := D.collarTorus_isInvariantSet.2 (γ t₀) hγt₀_mem
  have heq : γ t = η (t - t₀) := by
    have hγ_sh : ∀ s : ℝ, HasDerivAt (fun τ => γ (t₀ + τ)) (chart.V (γ (t₀ + s))) s := fun s => by
      have hsh : HasDerivAt (fun τ : ℝ => t₀ + τ) 1 s := by simpa using (hasDerivAt_id s).const_add t₀
      simpa [Function.comp_def] using (hγ_ode (t₀ + s)).2.scomp s hsh
    have hu := ode_unique_Icc isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn (abs_nonneg (t - t₀))
      (fun _ _ => trivial) (fun _ _ => trivial) (fun s _ => hγ_sh s) (fun s _ => (hη s).2)
      (by rw [add_zero, hη0]) (t - t₀) ⟨neg_abs_le _, le_abs_self _⟩
    simpa [add_sub_cancel] using hu
  rw [heq]
  exact (hη (t - t₀)).1

/-! ### 7. Ambient signed radial coordinate `ρ_rad` and absolute `j`-normal hyperbolicity -/

/-- Ambient `C^∞` signed radial distance `ρ_rad(p) = r_inv(p) - R(θ_inv p, φ_inv p)` on `U_amb`. -/
noncomputable def ρ_rad (p : Euc n) : ℝ :=
  chart.r_inv p - D.collarGraphR (chart.θ_inv p, chart.φ_inv p)

lemma ρ_rad_smooth : ContDiffOn ℝ ∞ D.ρ_rad chart.U_amb :=
  chart.hr_inv_smooth.sub (chart.hcomp_inv_smooth D.collarGraphR_smooth D.collarGraphR_periodic)

lemma ρ_rad_eq_on_Ψ {θ φ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    D.ρ_rad (chart.Ψ θ φ r) = r - D.collarGraphR (θ, φ) := by
  unfold ρ_rad
  rw [chart.hr_inv_Ψ θ φ r hr0 hr1]
  obtain ⟨k₁, k₂, hk₁, hk₂⟩ := chart.hθφ_inv_Ψ θ φ r hr0 hr1
  rw [hk₁, hk₂, periodic_int_prod_add_two_pi D.collarGraphR_periodic]

lemma ρ_rad_zero_on_torus (v : Euc 2) : D.ρ_rad (D.collarTorus.param v) = 0 := by
  rw [collarTorus, chart.hmkTorus_param]
  have hbd := D.collarGraphR_bounds (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
  rw [D.ρ_rad_eq_on_Ψ hbd.2.2.1 hbd.2.2.2, sub_self]

/-- Key quotient-norm equivalence via `ρ_rad`: on `D.collarTorus`, there exist `M_n, M_ℓ > 0`
such that for every `v₀ : Euc 2` and every `v ∈ ambientTangent M (D.collarTorus.param v₀)`:
- `v - (fderiv ℝ D.ρ_rad p v) • n_vec v₀ ∈ D.collarTorus.tangentAt v₀`,
- `quotNorm (D.collarTorus.tangentAt v₀) v ≤ M_n * |fderiv ℝ D.ρ_rad p v|`,
- `|fderiv ℝ D.ρ_rad p v| ≤ M_ℓ * quotNorm (D.collarTorus.tangentAt v₀) v`,
where `n_vec v₀ = deriv (fun r => chart.Ψ θ₀ φ₀ r) (R (θ₀, φ₀))`. -/
private lemma ρ_rad_quotNorm_equiv :
    ∃ M_n M_ℓ : ℝ, 0 < M_n ∧ 0 < M_ℓ ∧
      ∀ (v₀ : Euc 2),
        let p := D.collarTorus.param v₀
        let θ₀ := 2 * Real.pi * v₀.ofLp 0
        let φ₀ := 2 * Real.pi * v₀.ofLp 1
        let n_vec := deriv (fun r => chart.Ψ θ₀ φ₀ r) (D.collarGraphR (θ₀, φ₀))
        (∀ w ∈ D.collarTorus.tangentAt v₀, fderiv ℝ D.ρ_rad p w = 0) ∧
        (fderiv ℝ D.ρ_rad p n_vec = 1) ∧
        (∀ v ∈ ambientTangent M p, v - (fderiv ℝ D.ρ_rad p v) • n_vec ∈ D.collarTorus.tangentAt v₀) ∧
        (∀ v ∈ ambientTangent M p, quotNorm (D.collarTorus.tangentAt v₀) v ≤ M_n * |fderiv ℝ D.ρ_rad p v|) ∧
        (∀ v : Euc n, |fderiv ℝ D.ρ_rad p v| ≤ M_ℓ * quotNorm (D.collarTorus.tangentAt v₀) v) := by
  have hK_comp : IsCompact D.collarTorus.carrier := D.collarTorus.isCompact_carrier
  have hK_U : D.collarTorus.carrier ⊆ chart.U_amb := by
    rintro _ ⟨v₀, rfl⟩
    rw [collarTorus, chart.hmkTorus_param]
    have hbd := D.collarGraphR_bounds (2 * Real.pi * v₀.ofLp 0) (2 * Real.pi * v₀.ofLp 1)
    exact chart.hΨ_in_U _ _ _ hbd.2.2.1 hbd.2.2.2
  -- Upper bound M_ℓ on ‖fderiv ℝ D.ρ_rad p‖ over compact D.collarTorus.carrier
  have hfd_cont : ContinuousOn (fderiv ℝ D.ρ_rad) D.collarTorus.carrier :=
    (D.ρ_rad_smooth.continuousOn_fderiv_of_isOpen chart.hU_open (by simp)).mono hK_U
  obtain ⟨M_ℓ0, hM_ℓ0⟩ := hK_comp.exists_bound_of_continuousOn hfd_cont
  let M_ℓ : ℝ := max M_ℓ0 0 + 1
  have hM_ℓ_pos : 0 < M_ℓ := by positivity
  -- Upper bound M_n on ‖n_vec v₀‖ over compact [0, 1]²
  let n_vec_fn : ℝ × ℝ → Euc n := fun q =>
    fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (q.1, q.2, D.collarGraphR q) (0, 0, 1)
  have hopen3 : IsOpen {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < 1 / 4} :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
      (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
  have hn_cont : Continuous n_vec_fn := by
    have hfdΨ := chart.hΨ_smooth.continuousOn_fderiv_of_isOpen hopen3 (by simp)
    have hmap : Continuous (fun q : ℝ × ℝ => (q.1, q.2, D.collarGraphR q)) :=
      continuous_fst.prodMk (continuous_snd.prodMk D.collarGraphR_smooth.continuous)
    have hfd_comp : Continuous (fun q : ℝ × ℝ =>
        fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (q.1, q.2, D.collarGraphR q)) :=
      hfdΨ.comp_continuous hmap fun q => ⟨(D.collarGraphR_bounds q.1 q.2).2.2.1,
        (D.collarGraphR_bounds q.1 q.2).2.2.2⟩
    exact isBoundedBilinearMap_apply.continuous.comp (hfd_comp.prodMk continuous_const)
  have hrect_comp : IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_n0, hM_n0⟩ := hrect_comp.exists_bound_of_continuousOn hn_cont.continuousOn
  let M_n : ℝ := max M_n0 0 + 1
  have hM_n_pos : 0 < M_n := by positivity
  have hn_eq_deriv : ∀ θ φ : ℝ,
      deriv (fun r => chart.Ψ θ φ r) (D.collarGraphR (θ, φ)) = n_vec_fn (θ, φ) := by
    intro θ φ
    have hbd := D.collarGraphR_bounds θ φ
    have hdiff := (chart.hΨ_smooth.differentiableOn (by simp) (θ, φ, D.collarGraphR (θ, φ))
      ⟨hbd.2.2.1, hbd.2.2.2⟩).differentiableAt (hopen3.mem_nhds ⟨hbd.2.2.1, hbd.2.2.2⟩)
    have hl : HasDerivAt (fun r : ℝ => (θ, φ, r)) (0, 0, 1) (D.collarGraphR (θ, φ)) :=
      (hasDerivAt_const (D.collarGraphR (θ, φ)) θ).prodMk
        ((hasDerivAt_const (D.collarGraphR (θ, φ)) φ).prodMk (hasDerivAt_id (D.collarGraphR (θ, φ))))
    exact (hdiff.hasFDerivAt.comp_hasDerivAt (D.collarGraphR (θ, φ)) hl).deriv
  have hn_per : ∀ (θ φ : ℝ) (k₁ k₂ : ℤ),
      n_vec_fn (θ + 2 * Real.pi * (k₁ : ℝ), φ + 2 * Real.pi * (k₂ : ℝ)) = n_vec_fn (θ, φ) := by
    intro θ φ k₁ k₂
    rw [← hn_eq_deriv, ← hn_eq_deriv, periodic_int_prod_add_two_pi D.collarGraphR_periodic]
    congr 1; funext r; exact chart.hΨ_per_int θ φ r k₁ k₂
  have hn_bd : ∀ θ φ : ℝ, ‖deriv (fun r => chart.Ψ θ φ r) (D.collarGraphR (θ, φ))‖ ≤ M_n := by
    intro θ φ
    rw [hn_eq_deriv]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    let k₁ : ℤ := ⌊θ / (2 * Real.pi)⌋; set θ' := θ - 2 * Real.pi * (k₁ : ℝ)
    let k₂ : ℤ := ⌊φ / (2 * Real.pi)⌋; set φ' := φ - 2 * Real.pi * (k₂ : ℝ)
    have hθ'_mem : θ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ / (2 * Real.pi))); dsimp only [θ']; linarith,
       by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ / (2 * Real.pi))); dsimp only [θ']; linarith⟩
    have hφ'_mem : φ' ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (φ / (2 * Real.pi))); dsimp only [φ']; linarith,
       by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (φ / (2 * Real.pi))); dsimp only [φ']; linarith⟩
    rw [show θ = θ' + 2 * Real.pi * (k₁ : ℝ) by dsimp only [θ']; ring,
      show φ = φ' + 2 * Real.pi * (k₂ : ℝ) by dsimp only [φ']; ring, hn_per]
    linarith [hM_n0 (θ', φ') ⟨hθ'_mem, hφ'_mem⟩, le_max_left M_n0 0]
  refine ⟨M_n, M_ℓ, hM_n_pos, hM_ℓ_pos, fun v₀ => ?_⟩
  set p := D.collarTorus.param v₀
  set θ₀ := 2 * Real.pi * v₀.ofLp 0
  set φ₀ := 2 * Real.pi * v₀.ofLp 1
  set r₀ := D.collarGraphR (θ₀, φ₀)
  set n_vec := deriv (fun r => chart.Ψ θ₀ φ₀ r) r₀
  have hp_eq : p = chart.Ψ θ₀ φ₀ r₀ := chart.hmkTorus_param _ _ _ _ v₀
  have hbd0 := D.collarGraphR_bounds θ₀ φ₀
  have hp_U : p ∈ chart.U_amb := hK_U ⟨v₀, rfl⟩
  have hρ_diff : DifferentiableAt ℝ D.ρ_rad p :=
    (D.ρ_rad_smooth.differentiableOn (by simp) p hp_U).differentiableAt (chart.hU_open.mem_nhds hp_U)
  -- (1) fderiv ℝ D.ρ_rad p w = 0 for all w ∈ tangentAt v₀
  have hvan : ∀ w ∈ D.collarTorus.tangentAt v₀, fderiv ℝ D.ρ_rad p w = 0 := by
    rintro w ⟨u, rfl⟩
    have hl : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
    have hT_at : HasFDerivAt D.collarTorus.param (fderiv ℝ D.collarTorus.param v₀) (v₀ + (0 : ℝ) • u) := by
      simpa using (D.collarTorus.smooth.differentiable (by simp) v₀).hasFDerivAt
    have hd_T : HasDerivAt (fun s : ℝ => D.collarTorus.param (v₀ + s • u))
        (fderiv ℝ D.collarTorus.param v₀ u) 0 := by
      simpa [Function.comp_def] using hT_at.comp_hasDerivAt 0 hl
    have hρ_at : HasFDerivAt D.ρ_rad (fderiv ℝ D.ρ_rad p) (D.collarTorus.param (v₀ + (0 : ℝ) • u)) := by
      simpa [p] using hρ_diff.hasFDerivAt
    have hd_comp : HasDerivAt (fun s : ℝ => D.ρ_rad (D.collarTorus.param (v₀ + s • u)))
        (fderiv ℝ D.ρ_rad p (fderiv ℝ D.collarTorus.param v₀ u)) 0 := by
      simpa [Function.comp_def] using hρ_at.comp_hasDerivAt 0 hd_T
    have hzero : HasDerivAt (fun s : ℝ => D.ρ_rad (D.collarTorus.param (v₀ + s • u))) 0 0 := by
      have hfun : (fun s : ℝ => D.ρ_rad (D.collarTorus.param (v₀ + s • u))) = fun _ => 0 :=
        funext fun s => D.ρ_rad_zero_on_torus (v₀ + s • u)
      rw [hfun]; exact hasDerivAt_const 0 0
    exact hd_comp.unique hzero
  -- (2) fderiv ℝ D.ρ_rad p n_vec = 1
  have hnorm1 : fderiv ℝ D.ρ_rad p n_vec = 1 := by
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ₀, φ₀, r₀) ⟨hbd0.2.2.1, hbd0.2.2.2⟩).differentiableAt
      (hopen3.mem_nhds ⟨hbd0.2.2.1, hbd0.2.2.2⟩)
    have hl : HasDerivAt (fun r : ℝ => (θ₀, φ₀, r)) (0, 0, 1) r₀ :=
      (hasDerivAt_const r₀ θ₀).prodMk ((hasDerivAt_const r₀ φ₀).prodMk (hasDerivAt_id r₀))
    have hd_Ψ : HasDerivAt (fun r : ℝ => chart.Ψ θ₀ φ₀ r) n_vec r₀ := by
      have hc := hΨ_diff.hasFDerivAt.comp_hasDerivAt r₀ hl
      have hne := hn_eq_deriv θ₀ φ₀
      change HasDerivAt (fun r : ℝ => chart.Ψ θ₀ φ₀ r) (n_vec_fn (θ₀, φ₀)) r₀ at hc
      rwa [← hne] at hc
    have hd_comp : HasDerivAt (fun r : ℝ => D.ρ_rad (chart.Ψ θ₀ φ₀ r)) (fderiv ℝ D.ρ_rad p n_vec) r₀ := by
      have hρ_at : HasFDerivAt D.ρ_rad (fderiv ℝ D.ρ_rad p) (chart.Ψ θ₀ φ₀ r₀) := by
        rw [← hp_eq]; exact hρ_diff.hasFDerivAt
      simpa [Function.comp_def] using hρ_at.comp_hasDerivAt r₀ hd_Ψ
    have hev : (fun r : ℝ => D.ρ_rad (chart.Ψ θ₀ φ₀ r)) =ᶠ[𝓝 r₀] (fun r => r - r₀) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hbd0.2.2.1, hbd0.2.2.2⟩] with r ⟨h1, h2⟩
      exact D.ρ_rad_eq_on_Ψ h1 h2
    have hd_lin : HasDerivAt (fun r : ℝ => r - r₀) 1 r₀ := by simpa using (hasDerivAt_id r₀).sub_const r₀
    exact (hd_comp.congr_of_eventuallyEq hev.symm).unique hd_lin
  -- (3) For every v ∈ ambientTangent M p, v - (fderiv ℝ D.ρ_rad p v) • n_vec ∈ tangentAt v₀
  have hdecomp : ∀ v ∈ ambientTangent M p,
      v - (fderiv ℝ D.ρ_rad p v) • n_vec ∈ D.collarTorus.tangentAt v₀ := by
    intro v hv
    obtain ⟨a, b, c_r, hv_eq⟩ := chart.hambient_sub_range θ₀ φ₀ r₀ hbd0.2.2.1 hbd0.2.2.2 v (hp_eq ▸ hv)
    have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
    set u : Euc 2 := WithLp.toLp 2 ![a / (2 * Real.pi), b / (2 * Real.pi)]
    set w : Euc n := fderiv ℝ D.collarTorus.param v₀ u
    have hw_mem : w ∈ D.collarTorus.tangentAt v₀ := ⟨u, rfl⟩
    -- Compute w = fderiv Ψ (θ₀, φ₀, r₀) (a, b, dR)
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ₀, φ₀, r₀) ⟨hbd0.2.2.1, hbd0.2.2.2⟩).differentiableAt
      (hopen3.mem_nhds ⟨hbd0.2.2.1, hbd0.2.2.2⟩)
    set dR : ℝ := fderiv ℝ D.collarGraphR (θ₀, φ₀) (a, b)
    have hw_eq : w = fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ₀, φ₀, r₀) (a, b, dR) := by
      have hl : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
      have hT_at : HasFDerivAt D.collarTorus.param (fderiv ℝ D.collarTorus.param v₀) (v₀ + (0 : ℝ) • u) := by
        simpa using (D.collarTorus.smooth.differentiable (by simp) v₀).hasFDerivAt
      have hd1 : HasDerivAt (fun s : ℝ => D.collarTorus.param (v₀ + s • u)) w 0 := by
        simpa [Function.comp_def, w] using hT_at.comp_hasDerivAt 0 hl
      have hθs : HasDerivAt (fun s : ℝ => 2 * Real.pi * (v₀ + s • u).ofLp 0) a 0 := by
        have h : (fun s : ℝ => 2 * Real.pi * (v₀ + s • u).ofLp 0) = fun s => θ₀ + s * a := by
          ext s
          change 2 * Real.pi * (v₀.ofLp 0 + s * (a / (2 * Real.pi))) = 2 * Real.pi * v₀.ofLp 0 + s * a
          field_simp [h2pi_ne]
        rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add θ₀
      have hφs : HasDerivAt (fun s : ℝ => 2 * Real.pi * (v₀ + s • u).ofLp 1) b 0 := by
        have h : (fun s : ℝ => 2 * Real.pi * (v₀ + s • u).ofLp 1) = fun s => φ₀ + s * b := by
          ext s
          change 2 * Real.pi * (v₀.ofLp 1 + s * (b / (2 * Real.pi))) = 2 * Real.pi * v₀.ofLp 1 + s * b
          field_simp [h2pi_ne]
        rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add φ₀
      have hRs : HasDerivAt (fun s : ℝ => D.collarGraphR
          (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1)) dR 0 := by
        have hR_at : HasFDerivAt D.collarGraphR (fderiv ℝ D.collarGraphR (θ₀, φ₀))
            (2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 0, 2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 1) := by
          simpa [θ₀, φ₀] using (D.collarGraphR_smooth.differentiable (by simp) (θ₀, φ₀)).hasFDerivAt
        have h12 : HasDerivAt (fun s : ℝ => (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1))
            (a, b) 0 := hθs.prodMk hφs
        simpa [Function.comp_def, dR] using hR_at.comp_hasDerivAt 0 h12
      have hΨ_at : HasFDerivAt (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2)
          (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ₀, φ₀, r₀))
          (2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 0, 2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 1,
            D.collarGraphR (2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 0, 2 * Real.pi * (v₀ + (0 : ℝ) • u).ofLp 1)) := by
        simpa [θ₀, φ₀, r₀] using hΨ_diff.hasFDerivAt
      have hd2 : HasDerivAt (fun s : ℝ => D.collarTorus.param (v₀ + s • u))
          (fderiv ℝ (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) (θ₀, φ₀, r₀) (a, b, dR)) 0 := by
        have h123 : HasDerivAt (fun s : ℝ => (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1,
            D.collarGraphR (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1))) (a, b, dR) 0 :=
          hθs.prodMk (hφs.prodMk hRs)
        have hc := hΨ_at.comp_hasDerivAt 0 h123
        have hfun : (fun s : ℝ => D.collarTorus.param (v₀ + s • u)) =
            (fun q : ℝ × ℝ × ℝ => chart.Ψ q.1 q.2.1 q.2.2) ∘
              (fun s : ℝ => (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1,
                D.collarGraphR (2 * Real.pi * (v₀ + s • u).ofLp 0, 2 * Real.pi * (v₀ + s • u).ofLp 1))) :=
          funext fun s => chart.hmkTorus_param _ _ _ _ (v₀ + s • u)
        rw [hfun]; exact hc
      exact hd1.unique hd2
    have hdiff_eq : v - w = (c_r - dR) • n_vec := by
      rw [hv_eq, hw_eq, ← map_sub]
      dsimp only [n_vec, r₀]
      rw [hn_eq_deriv θ₀ φ₀]
      have hvec : (a, b, c_r) - (a, b, dR) = (c_r - dR) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_smul]
    have hcoef : fderiv ℝ D.ρ_rad p v = c_r - dR := by
      have h1 := congrArg (fderiv ℝ D.ρ_rad p) hdiff_eq
      rw [map_sub, map_smul, hvan w hw_mem, sub_zero, hnorm1, smul_eq_mul, mul_one] at h1
      exact h1
    rw [hcoef, ← hdiff_eq]
    have hrew : v - (v - w) = w := by abel
    rw [hrew]; exact hw_mem
  -- (4) Upper and lower quotNorm bounds
  refine ⟨hvan, hnorm1, hdecomp, ?_, ?_⟩
  · intro v hv
    have hw := hdecomp v hv
    have hrew : v = (fderiv ℝ D.ρ_rad p v) • n_vec + (v - (fderiv ℝ D.ρ_rad p v) • n_vec) := by abel
    conv_lhs => rw [hrew]
    rw [quotNorm_add_mem _ _ hw]
    calc quotNorm (D.collarTorus.tangentAt v₀) ((fderiv ℝ D.ρ_rad p v) • n_vec)
        ≤ ‖(fderiv ℝ D.ρ_rad p v) • n_vec‖ := quotNorm_le_norm _ _
      _ = |fderiv ℝ D.ρ_rad p v| * ‖n_vec‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |fderiv ℝ D.ρ_rad p v| * M_n := mul_le_mul_of_nonneg_left (hn_bd θ₀ φ₀) (abs_nonneg _)
      _ = M_n * |fderiv ℝ D.ρ_rad p v| := mul_comm _ _
  · intro v
    have hℓ_bd : ‖fderiv ℝ D.ρ_rad p‖ ≤ M_ℓ := by linarith [hM_ℓ0 p ⟨v₀, rfl⟩, le_max_left M_ℓ0 0]
    rw [← div_le_iff₀' hM_ℓ_pos]
    refine le_csInf (quotNorm_nonempty _ v) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [div_le_iff₀' hM_ℓ_pos]
    have hsub : fderiv ℝ D.ρ_rad p v = fderiv ℝ D.ρ_rad p (v - w) := by
      rw [map_sub, hvan w hw, sub_zero]
    rw [hsub]
    calc |fderiv ℝ D.ρ_rad p (v - w)| = ‖fderiv ℝ D.ρ_rad p (v - w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ D.ρ_rad p‖ * ‖v - w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_ℓ * ‖v - w‖ := mul_le_mul_of_nonneg_right hℓ_bd (norm_nonneg _)

/-- Uniform initial-lift and final-readout constants for the normal derivative along
`ε ↦ chart.Ψ θ₀ φ₀ (R (θ₀, φ₀) + ε)` on `[0, 2π] × ℝ`:
1. `C_end > 0`: `|ρ_rad (Ψ θ (φ_full θ u s) (r_full θ u s))| ≤ C_end * |s - h u|` for all
   `θ ∈ [0, 2π]`, `u ∈ ℝ`, `s ∈ Icc s₁ s₂`.
2. `C_init > 0`: for every `(θ₀, φ₀) ∈ [0, 2π] × ℝ`, there exist smooth local curves `u(ε), s(ε)`
   defined near `ε = 0` with `u(0) = u_inv θ₀ φ₀`, `s(0) = h (u(0))`,
   `φ_full θ₀ (u ε) (s ε) = φ₀`, `r_full θ₀ (u ε) (s ε) = R (θ₀, φ₀) + ε` near `ε = 0`, and
   `|s ε - h (u ε)| ≤ C_init * |ε|` eventually near `ε = 0`. -/
private lemma exists_normal_lift_and_readout_bounds :
    ∃ C_init C_end : ℝ, 0 < C_init ∧ 0 < C_end ∧
      (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u : ℝ, ∀ s ∈ Icc D.s₁ D.s₂,
        |D.ρ_rad (chart.Ψ θ (D.φ_full θ u s) (D.r_full θ u s))| ≤ C_end * |s - D.h u|) ∧
      (∀ θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ φ₀ : ℝ,
        ∃ u_c s_c : ℝ → ℝ,
          u_c 0 = D.u_inv θ₀ φ₀ ∧ s_c 0 = D.h (D.u_inv θ₀ φ₀) ∧
          (∀ᶠ ε in 𝓝 (0 : ℝ),
            D.φ_full θ₀ (u_c ε) (s_c ε) = φ₀ ∧
            D.r_full θ₀ (u_c ε) (s_c ε) = D.collarGraphR (θ₀, φ₀) + ε ∧
            s_c ε ∈ Icc D.s₁ D.s₂ ∧
            |s_c ε - D.h (u_c ε)| ≤ C_init * |ε|)) := by
  -- Smoothness of (θ, u, s) ↦ (φ_full θ u s, r_full θ u s) on Ioo (-3π) (3π) × ℝ × Ioo s₁ s₂
  let Ω : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo D.s_lo D.s_hi}
  have hΩ_open : IsOpen Ω := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  let Ω_θ : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo D.s_lo D.s_hi}
  have hΩ_θ_open : IsOpen Ω_θ :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hxs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
      (D.x_sol p.1 (2 * Real.pi * p.2.1) p.2.2, D.s_sol p.1 (2 * Real.pi * p.2.1) p.2.2)) Ω_θ := by
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (p.1, 2 * Real.pi * p.2.1, p.2.2)) :=
      contDiff_fst.prodMk ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
    exact (D.hx_sol_smooth.comp hmap.contDiffOn fun _ hp => hp).prodMk
      (D.hs_sol_smooth.comp hmap.contDiffOn fun _ hp => hp)
  let Ω_in : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo D.s₁ D.s₂}
  have hΩ_in_open : IsOpen Ω_in :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hΩ_in_sub : Ω_in ⊆ Ω_θ := fun _ hp => ⟨hp.1, lt_trans D.hs_lo_lt hp.2.1, lt_trans hp.2.2 D.hs₂_lt⟩
  have hIcc_in_Ioo3 : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), θ ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) :=
    fun θ hθ => ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hφr_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2)) Ω_in := by
    have hxs := hxs_cd.mono hΩ_in_sub
    have htrip : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (p.1, D.x_sol p.1 (2 * Real.pi * p.2.1) p.2.2, D.s_sol p.1 (2 * Real.pi * p.2.1) p.2.2)) Ω_in :=
      contDiffOn_fst.prodMk hxs
    have hmem : ∀ p ∈ Ω_in, (p.1, D.x_sol p.1 (2 * Real.pi * p.2.1) p.2.2,
        D.s_sol p.1 (2 * Real.pi * p.2.1) p.2.2) ∈ Ω := fun p hp =>
      D.hsol_mem p.1 (2 * Real.pi * p.2.1) p.2.2 (abs_lt.mpr hp.1).le (Ioo_subset_Icc_self hp.2)
    have hΔφ_c := D.hΔφ_smooth.comp htrip hmem
    have hΔs_c := D.hΔs_smooth.comp htrip hmem
    have hφ_c := (contDiffOn_fst (s := Set.univ).comp hxs (fun _ _ => trivial)).add hΔφ_c
    have hr_c := (contDiffOn_const (c := (1 : ℝ))).div
      (((contDiffOn_const (c := 2 * (D.N : ℝ))).add (contDiffOn_snd (s := Set.univ).comp hxs (fun _ _ => trivial))).add hΔs_c)
      fun p hp => by
        have h1 := (D.hΔs_in_ioo (θ := p.1) (x := D.x_sol p.1 (2 * Real.pi * p.2.1) p.2.2)
          (D.hsol_mem_inner p.1 (2 * Real.pi * p.2.1) p.2.2 (abs_lt.mpr hp.1).le (Ioo_subset_Icc_self hp.2))).1
        dsimp only [Function.comp_def]
        linarith [D.h2N_pos]
    exact hφ_c.prodMk hr_c
  have hφr_at : ∀ θ u s : ℝ, θ ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) → s ∈ Icc D.s₁ D.s₂ →
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2)) (θ, u, s) := by
    intro θ u s hθ hs
    have hp_Ω : (θ, u, s) ∈ Ω_θ := ⟨hθ, lt_of_lt_of_le D.hs_lo_lt hs.1, lt_of_le_of_lt hs.2 D.hs₂_lt⟩
    have hxs_at := (hxs_cd (θ, u, s) hp_Ω).contDiffAt (hΩ_θ_open.mem_nhds hp_Ω)
    have htrip_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ =>
        (p.1, D.x_sol p.1 (2 * Real.pi * p.2.1) p.2.2, D.s_sol p.1 (2 * Real.pi * p.2.1) p.2.2)) (θ, u, s) :=
      contDiffAt_fst.prodMk hxs_at
    have hmem0 : (θ, D.x_sol θ (2 * Real.pi * u) s, D.s_sol θ (2 * Real.pi * u) s) ∈ Ω :=
      D.hsol_mem θ (2 * Real.pi * u) s (abs_lt.mpr hθ).le hs
    have hΔφ_at := ((D.hΔφ_smooth _ hmem0).contDiffAt (hΩ_open.mem_nhds hmem0)).comp (θ, u, s) htrip_at
    have hΔs_at := ((D.hΔs_smooth _ hmem0).contDiffAt (hΩ_open.mem_nhds hmem0)).comp (θ, u, s) htrip_at
    have hφ_at := (contDiffAt_fst.comp (θ, u, s) hxs_at).add hΔφ_at
    have hr_at := (contDiffAt_const (c := (1 : ℝ))).div
      (((contDiffAt_const (c := 2 * (D.N : ℝ))).add (contDiffAt_snd.comp (θ, u, s) hxs_at)).add hΔs_at)
      (by have h1 := (D.hΔs_in_ioo (θ := θ) (x := D.x_sol θ (2 * Real.pi * u) s)
            (D.hsol_mem_inner θ (2 * Real.pi * u) s (abs_lt.mpr hθ).le hs)).1
          dsimp only [Function.comp_def]; linarith [D.h2N_pos])
    exact hφ_at.prodMk hr_at
  let F_end : ℝ × ℝ × ℝ → ℝ := fun p => D.r_full p.1 p.2.1 p.2.2 - D.collarGraphR (p.1, D.φ_full p.1 p.2.1 p.2.2)
  have hFend_at : ∀ θ u s : ℝ, θ ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) → s ∈ Icc D.s₁ D.s₂ →
      ContDiffAt ℝ ∞ F_end (θ, u, s) := fun θ u s hθ hs =>
    (contDiffAt_snd.comp _ (hφr_at θ u s hθ hs)).sub
      (D.collarGraphR_smooth.contDiffAt.comp _ (contDiffAt_fst.prodMk (contDiffAt_fst.comp _ (hφr_at θ u s hθ hs))))
  -- Open neighborhood of K_end = [0, 2π] × [0, 1] × [s₁, s₂] on which F_end is C^1
  let K_end : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ (Icc 0 1 ×ˢ Icc D.s₁ D.s₂)
  have hKend_comp : IsCompact K_end := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hFend_fd_cont : ContinuousOn (fun p => ‖fderiv ℝ F_end p‖) K_end := by
    intro p hp
    have hcd := hFend_at p.1 p.2.1 p.2.2 (hIcc_in_Ioo3 p.1 hp.1) hp.2.2
    exact (hcd.of_le (by simp)).continuousAt_fderiv one_ne_zero |>.norm.continuousWithinAt
  obtain ⟨C_end0, hC_end0⟩ := hKend_comp.exists_bound_of_continuousOn hFend_fd_cont
  let C_end : ℝ := max C_end0 0 + 1
  have hC_end_pos : 0 < C_end := by positivity
  have hC_end_bd : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u : ℝ, ∀ s ∈ Icc D.s₁ D.s₂,
      |D.ρ_rad (chart.Ψ θ (D.φ_full θ u s) (D.r_full θ u s))| ≤ C_end * |s - D.h u| := by
    intro θ hθ u s hs
    have hθ_lt : |θ| < 3 * Real.pi := abs_lt.mpr (hIcc_in_Ioo3 θ hθ)
    have hrb := D.r_full_bounds (θ := θ) (u := u) hθ_lt.le hs
    rw [D.ρ_rad_eq_on_Ψ hrb.2.2.1 hrb.2.2.2]
    change |F_end (θ, u, s)| ≤ C_end * |s - D.h u|
    have hF0 : F_end (θ, u, D.h u) = 0 := by
      dsimp only [F_end]
      change D.r_graph θ u - D.collarGraphR (θ, D.φ_graph θ u) = 0
      rw [D.collarGraphR_eq_loc_Icc hθ, D.u_inv_φ_graph hθ_lt, sub_self]
    rw [← sub_zero (F_end (θ, u, s)), ← hF0]
    let k : ℤ := ⌊u⌋
    set u' : ℝ := u - (k : ℝ)
    have hu'_mem : u' ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u), le_of_lt (by linarith [Int.lt_floor_add_one u])⟩
    have hF_per : ∀ s' ∈ Icc D.s₁ D.s₂, F_end (θ, u, s') = F_end (θ, u', s') := by
      intro s' hs'
      have hu_eq : 2 * Real.pi * u = 2 * Real.pi * u' + 2 * Real.pi * (k : ℝ) := by dsimp only [u']; ring
      have ⟨hx, hs''⟩ := D.hsol_equiv_int (θ := θ) (x₀ := 2 * Real.pi * u') hθ_lt.le hs' k
      have hΔ_int : ∀ x s'', s'' ∈ Ioo D.s_lo D.s_hi →
          D.Δφ θ (x + 2 * Real.pi * (k : ℝ)) s'' = D.Δφ θ x s'' ∧
          D.Δs θ (x + 2 * Real.pi * (k : ℝ)) s'' = D.Δs θ x s'' := fun x s'' hs'' =>
        ⟨periodic_int_add_two_pi (f := fun a => D.Δφ θ a s'') (fun a => (D.hΔ_per θ a s'' hs'').2.1) x k,
         periodic_int_add_two_pi (f := fun a => D.Δs θ a s'') (fun a => (D.hΔ_per θ a s'' hs'').2.2.2) x k⟩
      have hΔ' := hΔ_int (D.x_sol θ (2 * Real.pi * u') s') (D.s_sol θ (2 * Real.pi * u') s')
        (D.hsol_mem θ (2 * Real.pi * u') s' hθ_lt.le hs')
      have hφ_eq : D.φ_full θ u s' = D.φ_full θ u' s' + 2 * Real.pi * (k : ℝ) := by
        unfold φ_full; rw [hu_eq, hx, hs'', hΔ'.1]; ring
      have hr_eq : D.r_full θ u s' = D.r_full θ u' s' := by
        unfold r_full; rw [hu_eq, hx, hs'', hΔ'.2]
      dsimp only [F_end]
      rw [hr_eq, hφ_eq]
      have hR_per := periodic_int_prod_add_two_pi D.collarGraphR_periodic θ (D.φ_full θ u' s') 0 k
      simp only [Int.cast_zero, mul_zero, add_zero] at hR_per
      rw [hR_per]
    have hhu : D.h u = D.h u' := by
      have : u = u' + (k : ℝ) := by dsimp only [u']; ring
      rw [this]; exact periodic_add_int D.hh_per u' k
    rw [hF_per s hs, hF_per (D.h u) (Ioo_subset_Icc_self (D.hh_mem u)), hhu]
    have hdiff : ∀ s' ∈ Icc D.s₁ D.s₂, DifferentiableAt ℝ (fun r => F_end (θ, u', r)) s' ∧
        ‖deriv (fun r => F_end (θ, u', r)) s'‖ ≤ C_end := by
      intro s' hs'
      have hfd := ((hFend_at θ u' s' (hIcc_in_Ioo3 θ hθ) hs').differentiableAt (by simp)).hasFDerivAt
      have hl : HasDerivAt (fun r : ℝ => (θ, u', r)) (0, 0, 1) s' :=
        (hasDerivAt_const s' θ).prodMk ((hasDerivAt_const s' u').prodMk (hasDerivAt_id s'))
      have hc := hfd.comp_hasDerivAt s' hl
      change HasDerivAt (fun r => F_end (θ, u', r)) (fderiv ℝ F_end (θ, u', s') (0, 0, 1)) s' at hc
      refine ⟨hc.differentiableAt, ?_⟩
      rw [hc.deriv]
      have hnorm1 : ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      calc ‖fderiv ℝ F_end (θ, u', s') (0, 0, 1)‖
          ≤ ‖fderiv ℝ F_end (θ, u', s')‖ * ‖((0 : ℝ), (0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ F_end (θ, u', s')‖ := by rw [hnorm1, mul_one]
        _ ≤ C_end := by
          have hb := hC_end0 (θ, u', s') ⟨hθ, hu'_mem, hs'⟩
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
          linarith [le_max_left C_end0 0]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun r => F_end (θ, u', r))
      (fun r hr => (hdiff r hr).1) (fun r hr => (hdiff r hr).2)
      (convex_Icc D.s₁ D.s₂) (Ioo_subset_Icc_self (D.hh_mem u')) hs
    simpa [Real.norm_eq_abs] using hmvt
  -- Part 2: Invertibility of G_{θ₀}(u, s) = (φ_full θ₀ u s, r_full θ₀ u s) at (u₀, h u₀) for θ₀ ∈ [0, 2π]
  -- First show D_{(u, s)} (x_sol θ₀ (2π u) s, s_sol θ₀ (2π u) s) is injective at every θ₀ ∈ [0, 2π], u₀ ∈ ℝ,
  -- by factoring the backward flow into 3 steps of length θ₀ / 3 ≤ 2π / 3 < 3π / 4 so all times stay in (-3π, 3π)!
  have hDF1_inj : ∀ (θ₀ : ℝ), θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) → ∀ (u₀ : ℝ),
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ =>
        (D.x_sol θ₀ (2 * Real.pi * q.1) q.2, D.s_sol θ₀ (2 * Real.pi * q.1) q.2)) (u₀, D.h u₀)) := by
    intro θ₀ hθ₀ u₀
    set x₀ := 2 * Real.pi * u₀; set s₀ := D.h u₀
    have hs₀_ioo : s₀ ∈ Ioo D.s_lo D.s_hi := ⟨lt_trans D.hs_lo_lt (D.hh_mem u₀).1, lt_trans (D.hh_mem u₀).2 D.hs₂_lt⟩
    let V_aug : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1, D.V_x p.1 p.2.1 p.2.2, D.V_s p.1 p.2.1 p.2.2)
    have hV_cd : ContDiffOn ℝ 1 V_aug Ω :=
      contDiffOn_const.prodMk ((D.hVx_smooth.of_le (by simp)).prodMk (D.hVs_smooth.of_le (by simp)))
    have hstep : ∀ (a b : ℝ), a ∈ Icc (0 : ℝ) (2 * Real.pi) → b ∈ Icc (0 : ℝ) (2 * Real.pi) →
        |b - a| ≤ 3 * Real.pi / 4 →
        ∃ L : ℝ × ℝ → ℝ × ℝ,
          DifferentiableAt ℝ L (D.x_sol b x₀ s₀, D.s_sol b x₀ s₀) ∧
          (fun q : ℝ × ℝ => L (D.x_sol b (2 * Real.pi * q.1) q.2, D.s_sol b (2 * Real.pi * q.1) q.2)) =ᶠ[𝓝 (u₀, s₀)]
            (fun q : ℝ × ℝ => (D.x_sol a (2 * Real.pi * q.1) q.2, D.s_sol a (2 * Real.pi * q.1) q.2)) := by
      intro a b ha hb hba
      set T := |b - a| + 1 / 8
      have hT_pos : 0 < T := by positivity
      have hb_τ_le3 : ∀ τ ∈ Icc (-T) T, |b + τ| ≤ 3 * Real.pi := fun τ hτ => by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        dsimp only [T] at hτ
        exact abs_le.mpr ⟨by linarith [hb.1, hτ.1, hba, hpi3], by linarith [hb.2, hτ.2, hba, hpi3]⟩
      set xb := D.x_sol b x₀ s₀; set sb := D.s_sol b x₀ s₀
      have hb_le3 : |b| ≤ 3 * Real.pi := (abs_lt.mpr (hIcc_in_Ioo3 b hb)).le
      have hK_pt : IsCompact ({(b, xb, sb)} : Set (ℝ × ℝ × ℝ)) := isCompact_singleton
      have hK_sub : {(b, xb, sb)} ⊆ Ω := by
        rintro _ rfl; exact D.hsol_mem b x₀ s₀ hb_le3 (Ioo_subset_Icc_self (D.hh_mem u₀))
      obtain ⟨U_b, Φ_b, hUb_open, hKb_sub, _, hΦb0, hΦb_ode⟩ :=
        exists_flow_on_compact hΩ_open hV_cd hK_pt hK_sub hT_pos.le
          (fun p hp => by
            rcases hp with rfl
            refine ⟨fun τ => (b + τ, D.x_sol (b + τ) x₀ s₀, D.s_sol (b + τ) x₀ s₀), by simp [xb, sb],
              fun τ hτ => ⟨D.hsol_mem (b + τ) x₀ s₀ (hb_τ_le3 τ hτ) (Ioo_subset_Icc_self (D.hh_mem u₀)), ?_⟩⟩
            have hsh : HasDerivAt (fun r : ℝ => b + r) 1 τ := by simpa using (hasDerivAt_id τ).const_add b
            have ⟨hdx, hds⟩ := D.hsol_ode x₀ s₀ (Ioo_subset_Icc_self (D.hh_mem u₀)) (b + τ) (hb_τ_le3 τ hτ)
            have hdx' : HasDerivAt (fun r => D.x_sol (b + r) x₀ s₀)
                (D.V_x (b + τ) (D.x_sol (b + τ) x₀ s₀) (D.s_sol (b + τ) x₀ s₀)) τ := by
              simpa [Function.comp_def] using hdx.scomp τ hsh
            have hds' : HasDerivAt (fun r => D.s_sol (b + r) x₀ s₀)
                (D.V_s (b + τ) (D.x_sol (b + τ) x₀ s₀) (D.s_sol (b + τ) x₀ s₀)) τ := by
              simpa [Function.comp_def] using hds.scomp τ hsh
            exact hsh.prodMk (hdx'.prodMk hds'))
      have hab_in : a - b ∈ Ioo (-T) T := by
        have h1 : |a - b| = |b - a| := abs_sub_comm a b
        have h2 := abs_le.mp (le_of_eq h1)
        exact ⟨by dsimp only [T]; linarith [h2.1], by dsimp only [T]; linarith [h2.2]⟩
      have hΦb_cd : ContDiffOn ℝ ∞ (Φ_b (a - b)) U_b :=
        contDiffOn_flow hΩ_open hUb_open (contDiffOn_const.prodMk (D.hVx_smooth.prodMk D.hVs_smooth))
          hT_pos.le hΦb0 hΦb_ode hab_in
      let L : ℝ × ℝ → ℝ × ℝ := fun p => ((Φ_b (a - b) (b, p.1, p.2)).2.1, (Φ_b (a - b) (b, p.1, p.2)).2.2)
      have hL_diff : DifferentiableAt ℝ L (xb, sb) := by
        have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Φ_b (a - b) (b, p.1, p.2)) (xb, sb) :=
          ((hΦb_cd _ (hKb_sub rfl)).contDiffAt (hUb_open.mem_nhds (hKb_sub rfl))).comp _
            (contDiffAt_const.prodMk contDiffAt_id)
        exact ((contDiffAt_fst.comp _ (contDiffAt_snd.comp _ h1)).prodMk
          (contDiffAt_snd.comp _ (contDiffAt_snd.comp _ h1))).differentiableAt (by simp)
      have hFb_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
          (D.x_sol b (2 * Real.pi * q.1) q.2, D.s_sol b (2 * Real.pi * q.1) q.2)) (u₀, s₀) :=
        ((hxs_cd (b, u₀, s₀) ⟨hIcc_in_Ioo3 b hb, hs₀_ioo⟩).contDiffAt
          (hΩ_θ_open.mem_nhds ⟨hIcc_in_Ioo3 b hb, hs₀_ioo⟩)).comp (u₀, s₀)
            (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by simp)
      refine ⟨L, hL_diff, ?_⟩
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), q.2 ∈ Ioo D.s₁ D.s₂ :=
        continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds (D.hh_mem u₀))
      have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), (b, D.x_sol b (2 * Real.pi * q.1) q.2, D.s_sol b (2 * Real.pi * q.1) q.2) ∈ U_b :=
        (continuousAt_const.prodMk hFb_diff.continuousAt).eventually (hUb_open.mem_nhds (hKb_sub rfl))
      filter_upwards [h1, h2] with q hq_s hq_U
      have hq_mem : q.2 ∈ Icc D.s₁ D.s₂ := Ioo_subset_Icc_self hq_s
      have heq := ode_unique_Icc hΩ_open hV_cd hT_pos.le
        (fun τ hτ => (hΦb_ode _ hq_U τ hτ).1)
        (fun τ hτ => D.hsol_mem (b + τ) (2 * Real.pi * q.1) q.2 (hb_τ_le3 τ hτ) hq_mem)
        (fun τ hτ => (hΦb_ode _ hq_U τ hτ).2)
        (fun τ hτ => by
          have hsh : HasDerivAt (fun r : ℝ => b + r) 1 τ := by simpa using (hasDerivAt_id τ).const_add b
          have ⟨hdx, hds⟩ := D.hsol_ode (2 * Real.pi * q.1) q.2 hq_mem (b + τ) (hb_τ_le3 τ hτ)
          have hdx' : HasDerivAt (fun r => D.x_sol (b + r) (2 * Real.pi * q.1) q.2)
              (D.V_x (b + τ) (D.x_sol (b + τ) (2 * Real.pi * q.1) q.2) (D.s_sol (b + τ) (2 * Real.pi * q.1) q.2)) τ := by
            simpa [Function.comp_def] using hdx.scomp τ hsh
          have hds' : HasDerivAt (fun r => D.s_sol (b + r) (2 * Real.pi * q.1) q.2)
              (D.V_s (b + τ) (D.x_sol (b + τ) (2 * Real.pi * q.1) q.2) (D.s_sol (b + τ) (2 * Real.pi * q.1) q.2)) τ := by
            simpa [Function.comp_def] using hds.scomp τ hsh
          exact hsh.prodMk (hdx'.prodMk hds'))
        (by rw [hΦb0 _ hq_U]; simp)
        (a - b) (Ioo_subset_Icc_self hab_in)
      dsimp only [L]
      rw [heq, add_sub_cancel]
    -- Apply hstep 3 times: θ₀ → (2/3)θ₀ → (1/3)θ₀ → 0!
    set θ1 := θ₀ / 3; set θ2 := 2 * θ₀ / 3
    have hθ1 : θ1 ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by dsimp only [θ1]; linarith [hθ₀.1], by dsimp only [θ1]; linarith [hθ₀.2, Real.pi_pos]⟩
    have hθ2 : θ2 ∈ Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨by dsimp only [θ2]; linarith [hθ₀.1], by dsimp only [θ2]; linarith [hθ₀.2, Real.pi_pos]⟩
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    have hd_bd : |θ₀ / 3| ≤ 3 * Real.pi / 4 := abs_le.mpr ⟨by linarith [hθ₀.1, Real.pi_pos], by linarith [hθ₀.2, Real.pi_pos]⟩
    obtain ⟨L3, hL3_d, hL3_ev⟩ := hstep θ2 θ₀ hθ2 hθ₀ (by convert hd_bd using 2; dsimp only [θ2]; ring)
    obtain ⟨L2, hL2_d, hL2_ev⟩ := hstep θ1 θ2 hθ1 hθ2 (by convert hd_bd using 2; dsimp only [θ1, θ2]; ring)
    obtain ⟨L1, hL1_d, hL1_ev⟩ := hstep 0 θ1 h0_mem hθ1 (by convert hd_bd using 2; dsimp only [θ1]; ring)
    let F1 : ℝ × ℝ → ℝ × ℝ := fun q => (D.x_sol θ₀ (2 * Real.pi * q.1) q.2, D.s_sol θ₀ (2 * Real.pi * q.1) q.2)
    let L_back : ℝ × ℝ → ℝ × ℝ := fun p => ((L1 (L2 (L3 p))).1 / (2 * Real.pi), (L1 (L2 (L3 p))).2)
    have hL3_0 : L3 (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) = (D.x_sol θ2 x₀ s₀, D.s_sol θ2 x₀ s₀) := hL3_ev.self_of_nhds
    have hL2_0 : L2 (D.x_sol θ2 x₀ s₀, D.s_sol θ2 x₀ s₀) = (D.x_sol θ1 x₀ s₀, D.s_sol θ1 x₀ s₀) := hL2_ev.self_of_nhds
    have hLback_diff : DifferentiableAt ℝ L_back (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) := by
      have hcomp23 : DifferentiableAt ℝ (L2 ∘ L3) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) := by
        rw [← hL3_0] at hL2_d; exact hL2_d.comp _ hL3_d
      have hcomp123 : DifferentiableAt ℝ (L1 ∘ (L2 ∘ L3)) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) := by
        have hval : (L2 ∘ L3) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) = (D.x_sol θ1 x₀ s₀, D.s_sol θ1 x₀ s₀) := by
          simp [hL3_0, hL2_0]
        rw [← hval] at hL1_d; exact hL1_d.comp _ hcomp23
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (L1 (L2 (L3 p))).1) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) :=
        differentiableAt_fst.comp (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) hcomp123
      have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => (L1 (L2 (L3 p))).2) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) :=
        differentiableAt_snd.comp (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) hcomp123
      have hdiv : DifferentiableAt ℝ (fun x : ℝ => x / (2 * Real.pi))
          ((L1 (L2 (L3 (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀)))).1) :=
        ((hasDerivAt_id _).div_const (2 * Real.pi)).differentiableAt
      have h1' : DifferentiableAt ℝ (fun p : ℝ × ℝ => (L1 (L2 (L3 p))).1 / (2 * Real.pi)) (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) := by
        simpa [Function.comp_def] using hdiv.comp (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀) h1
      exact h1'.prodMk h2
    have hF1_diff : DifferentiableAt ℝ F1 (u₀, s₀) :=
      ((hxs_cd (θ₀, u₀, s₀) ⟨hIcc_in_Ioo3 θ₀ hθ₀, hs₀_ioo⟩).contDiffAt
        (hΩ_θ_open.mem_nhds ⟨hIcc_in_Ioo3 θ₀ hθ₀, hs₀_ioo⟩)).comp (u₀, s₀)
          (contDiffAt_const.prodMk contDiffAt_id) |>.differentiableAt (by simp)
    have hleft_ev : (fun q => L_back (F1 q)) =ᶠ[𝓝 (u₀, s₀)] id := by
      have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), q.2 ∈ Ioo D.s_lo D.s_hi :=
        continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds hs₀_ioo)
      filter_upwards [hL3_ev, hL2_ev, hL1_ev, h1] with q hq3 hq2 hq1 hqs
      have h2pi_ne : 2 * Real.pi ≠ 0 := by positivity
      have ⟨hzx, hzs⟩ := D.hsol_zero (2 * Real.pi * q.1) q.2 hqs
      dsimp only [L_back, F1]
      rw [hq3, hq2, hq1, hzx, hzs]
      ext
      · dsimp only; exact mul_div_cancel_left₀ _ h2pi_ne
      · rfl
    have hcomp_id : (fderiv ℝ L_back (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀)).comp (fderiv ℝ F1 (u₀, s₀)) =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have hc := fderiv_comp (u₀, s₀) hLback_diff hF1_diff
      have heq : fderiv ℝ (fun q => L_back (F1 q)) (u₀, s₀) = fderiv ℝ id (u₀, s₀) := hleft_ev.fderiv_eq
      rw [fderiv_id] at heq
      exact hc.symm.trans heq
    intro v₁ v₂ hEq
    have h := congrArg (fderiv ℝ L_back (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀)) hEq
    change ((fderiv ℝ L_back (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀)).comp (fderiv ℝ F1 (u₀, s₀))) v₁ =
      ((fderiv ℝ L_back (D.x_sol θ₀ x₀ s₀, D.s_sol θ₀ x₀ s₀)).comp (fderiv ℝ F1 (u₀, s₀))) v₂ at h
    rw [hcomp_id] at h; exact h
  -- Next show D_{(x, s)} (x + Δφ, 1/(2N + s + Δs)) is injective at every (θ₀, x, s) with s ∈ Ioo s₁ s₂!
  have hDF2_inj : ∀ (θ₀ x s : ℝ), s ∈ Ioo D.s₁ D.s₂ →
      Function.Injective (fderiv ℝ (fun q : ℝ × ℝ =>
        (q.1 + D.Δφ θ₀ q.1 q.2, 1 / (2 * (D.N : ℝ) + q.2 + D.Δs θ₀ q.1 q.2))) (x, s)) := by
    intro θ₀ x s hs
    have hs_ioo : s ∈ Ioo D.s_lo D.s_hi := ⟨lt_trans D.hs_lo_lt hs.1, lt_trans hs.2 D.hs₂_lt⟩
    let W_map : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + D.Δφ θ₀ q.1 q.2, q.2 + D.Δs θ₀ q.1 q.2)
    have hΔ_at : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) :=
      (((D.hΔφ_smooth (θ₀, x, s) hs_ioo).contDiffAt (hΩ_open.mem_nhds hs_ioo)).comp (x, s)
        (contDiffAt_const.prodMk contDiffAt_id)).prodMk
      (((D.hΔs_smooth (θ₀, x, s) hs_ioo).contDiffAt (hΩ_open.mem_nhds hs_ioo)).comp (x, s)
        (contDiffAt_const.prodMk contDiffAt_id))
    have hW_diff : DifferentiableAt ℝ W_map (x, s) :=
      (contDiffAt_id.add hΔ_at).differentiableAt (by simp)
    -- Step A: D W_map (x, s) is injective because ‖DΔ(v)‖ ≤ (1/2) ‖v‖!
    have hDW_inj : Function.Injective (fderiv ℝ W_map (x, s)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hΔ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) :=
        hΔ_at.differentiableAt (by simp)
      have hW_eq : fderiv ℝ W_map (x, s) v = v + fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v := by
        have h1 : HasFDerivAt W_map (ContinuousLinearMap.id ℝ (ℝ × ℝ) +
            fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s)) (x, s) :=
          (hasFDerivAt_id (x, s)).add hΔ_diff.hasFDerivAt
        rw [h1.fderiv]; rfl
      -- Bound ‖fderiv Δ (x, s) v‖ ≤ (1/2) ‖v‖ via directional limit t → 0⁺
      have hDΔ_le : ‖fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        have hl : HasDerivAt (fun t : ℝ => (x, s) + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (x, s)
        have hΔ_at' : HasFDerivAt (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2))
            (fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s)) ((x, s) + (0 : ℝ) • v) := by
          simpa using hΔ_diff.hasFDerivAt
        have hd := hΔ_at'.comp_hasDerivAt 0 hl
        have hslope : Tendsto (fun n : ℕ => ((n : ℝ) + 1) •
            ((D.Δφ θ₀ (x + ((n : ℝ) + 1)⁻¹ * v.1) (s + ((n : ℝ) + 1)⁻¹ * v.2),
              D.Δs θ₀ (x + ((n : ℝ) + 1)⁻¹ * v.1) (s + ((n : ℝ) + 1)⁻¹ * v.2)) -
             (D.Δφ θ₀ x s, D.Δs θ₀ x s))) atTop
            (nhds (fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v)) := by
          have h1 := hasDerivAt_iff_tendsto_slope.mp hd
          have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
              (Filter.Eventually.of_forall fun n => inv_ne_zero (by positivity))
          simpa [Function.comp_def, slope_def_module, sub_zero, inv_inv] using h1.comp ht
        refine le_of_tendsto hslope.norm ?_
        have hev_s : ∀ᶠ n : ℕ in atTop, s + ((n : ℝ) + 1)⁻¹ * v.2 ∈ Ioo D.s₁ D.s₂ := by
          have ht0 : Tendsto (fun n : ℕ => s + ((n : ℝ) + 1)⁻¹ * v.2) atTop (nhds s) := by
            have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
              simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa using (h0.mul_const v.2).const_add s
          exact ht0.eventually (isOpen_Ioo.mem_nhds hs)
        filter_upwards [hev_s] with n hn
        have ⟨hl1, hl2⟩ := D.hΔ_lip θ₀ (x + ((n : ℝ) + 1)⁻¹ * v.1) (s + ((n : ℝ) + 1)⁻¹ * v.2) x s
          (Ioo_subset_Icc_self hn) (Ioo_subset_Icc_self hs)
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Prod.norm_def]
        have h1 : |x + ((n : ℝ) + 1)⁻¹ * v.1 - x| = ((n : ℝ) + 1)⁻¹ * |v.1| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        have h2 : |s + ((n : ℝ) + 1)⁻¹ * v.2 - s| = ((n : ℝ) + 1)⁻¹ * |v.2| := by
          rw [add_sub_cancel_left, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        rw [h1, h2] at hl1 hl2
        have hv1 : |v.1| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have hv2 : |v.2| ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have hmax : max ‖D.Δφ θ₀ (x + ((n : ℝ) + 1)⁻¹ * v.1) (s + ((n : ℝ) + 1)⁻¹ * v.2) - D.Δφ θ₀ x s‖
            ‖D.Δs θ₀ (x + ((n : ℝ) + 1)⁻¹ * v.1) (s + ((n : ℝ) + 1)⁻¹ * v.2) - D.Δs θ₀ x s‖ ≤
            ((n : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * ‖v‖) := by
          rw [max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
          exact ⟨by linarith [mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) (inv_nonneg.mpr hpos.le)],
                 by linarith [mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) (inv_nonneg.mpr hpos.le)]⟩
        calc ((n : ℝ) + 1) * max _ _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * ‖v‖)) :=
              mul_le_mul_of_nonneg_left hmax hpos.le
          _ = (1 / 2 : ℝ) * ‖v‖ := by field_simp [hpos.ne']
      rw [hW_eq] at hv
      have hnorm : ‖v‖ = ‖fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v‖ := by
        have hveq : v = -(fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v) :=
          eq_neg_of_add_eq_zero_left hv
        calc ‖v‖ = ‖-(fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v)‖ := congrArg norm hveq
          _ = ‖fderiv ℝ (fun q : ℝ × ℝ => (D.Δφ θ₀ q.1 q.2, D.Δs θ₀ q.1 q.2)) (x, s) v‖ := norm_neg _
      have hv0 : ‖v‖ = 0 := by linarith [norm_nonneg v]
      exact norm_eq_zero.mp hv0
    -- Step B: compose with (φ, s') ↦ (φ, 1 / (2N + s')) whose derivative is diag(1, -1/(2N+s')²)
    let Ψ_r : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 1 / (2 * (D.N : ℝ) + p.2))
    set s' := s + D.Δs θ₀ x s
    have hs'_pos : 0 < 2 * (D.N : ℝ) + s' := by
      have := (D.hΔs_in_ioo (θ := θ₀) (x := x) ⟨lt_trans D.hs_lo_δ hs.1, lt_trans hs.2 D.hs_hi_δ⟩).1
      linarith [D.h2N_pos]
    have hΨr_fd : HasFDerivAt Ψ_r
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((-(1 / (2 * (D.N : ℝ) + s') ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (W_map (x, s)) := by
      have h1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (W_map (x, s)) := hasFDerivAt_fst
      have h2_1d : HasDerivAt (fun z : ℝ => 1 / (2 * (D.N : ℝ) + z)) (-(1 / (2 * (D.N : ℝ) + s') ^ 2)) s' := by
        have h := ((hasDerivAt_id s').const_add (2 * (D.N : ℝ))).inv hs'_pos.ne'
        convert h using 1
        · funext z; simp [one_div]
        · dsimp only [id]; ring
      have h2 : HasFDerivAt (fun p : ℝ × ℝ => 1 / (2 * (D.N : ℝ) + p.2))
          ((-(1 / (2 * (D.N : ℝ) + s') ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (W_map (x, s)) := by
        have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (W_map (x, s)) :=
          hasFDerivAt_snd
        exact HasDerivAt.comp_hasFDerivAt (W_map (x, s)) (h₂ := fun z : ℝ => 1 / (2 * (D.N : ℝ) + z)) h2_1d hsnd
      exact h1.prodMk h2
    have hΨr_inj : Function.Injective (fderiv ℝ Ψ_r (W_map (x, s))) := by
      rw [hΨr_fd.fderiv]
      intro a b hEq
      have h1 : a.1 = b.1 := by simpa using congrArg Prod.fst hEq
      have h2 : -(1 / (2 * (D.N : ℝ) + s') ^ 2) * a.2 = -(1 / (2 * (D.N : ℝ) + s') ^ 2) * b.2 := by
        simpa using congrArg Prod.snd hEq
      have hne : -(1 / (2 * (D.N : ℝ) + s') ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
      exact Prod.ext h1 (mul_left_cancel₀ hne h2)
    have hcomp_eq : (fun q : ℝ × ℝ => (q.1 + D.Δφ θ₀ q.1 q.2, 1 / (2 * (D.N : ℝ) + q.2 + D.Δs θ₀ q.1 q.2))) =
        Ψ_r ∘ W_map := by
      ext q <;> [rfl; (dsimp only [Function.comp_def, Ψ_r, W_map]; rw [add_assoc])]
    rw [hcomp_eq, fderiv_comp (x, s) hΨr_fd.differentiableAt hW_diff]
    exact hΨr_inj.comp hDW_inj
  -- Combine: for every θ₀ ∈ [0, 2π] and u₀ ∈ ℝ, DG_{θ₀}(u₀, h u₀) is injective, hence invertible!
  let G_map : ℝ → ℝ × ℝ → ℝ × ℝ := fun θ₀ q => (D.φ_full θ₀ q.1 q.2, D.r_full θ₀ q.1 q.2)
  have hDG_inj : ∀ θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ u₀ : ℝ,
      Function.Injective (fderiv ℝ (G_map θ₀) (u₀, D.h u₀)) := by
    intro θ₀ hθ₀ u₀
    have hθ₀_lt := hIcc_in_Ioo3 θ₀ hθ₀
    have hslice := D.hh_slice_mem θ₀ u₀ (abs_lt.mpr hθ₀_lt).le
    have hs_in : D.s_sol θ₀ (2 * Real.pi * u₀) (D.h u₀) ∈ Ioo D.s₁ D.s₂ :=
      ⟨by linarith [hslice.1, D.hδ_s_nn], by linarith [hslice.2, D.hδ_s_nn]⟩
    let F1 : ℝ × ℝ → ℝ × ℝ := fun q => (D.x_sol θ₀ (2 * Real.pi * q.1) q.2, D.s_sol θ₀ (2 * Real.pi * q.1) q.2)
    let F2 : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + D.Δφ θ₀ q.1 q.2, 1 / (2 * (D.N : ℝ) + q.2 + D.Δs θ₀ q.1 q.2))
    have hG_eq : G_map θ₀ = F2 ∘ F1 := rfl
    have hs₀_ioo : D.h u₀ ∈ Ioo D.s_lo D.s_hi := ⟨lt_trans D.hs_lo_lt (D.hh_mem u₀).1, lt_trans (D.hh_mem u₀).2 D.hs₂_lt⟩
    have hF1_diff : DifferentiableAt ℝ F1 (u₀, D.h u₀) :=
      (((hxs_cd (θ₀, u₀, D.h u₀) ⟨hθ₀_lt, hs₀_ioo⟩).contDiffAt (hΩ_θ_open.mem_nhds ⟨hθ₀_lt, hs₀_ioo⟩)).comp (u₀, D.h u₀)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hF2_diff : DifferentiableAt ℝ F2 (F1 (u₀, D.h u₀)) := by
      have hs_ioo' : (F1 (u₀, D.h u₀)).2 ∈ Ioo D.s_lo D.s_hi := ⟨lt_trans D.hs_lo_lt hs_in.1, lt_trans hs_in.2 D.hs₂_lt⟩
      have hΔφ_at := ((D.hΔφ_smooth (θ₀, (F1 (u₀, D.h u₀)).1, (F1 (u₀, D.h u₀)).2) hs_ioo').contDiffAt
        (hΩ_open.mem_nhds hs_ioo')).comp _ (contDiffAt_const.prodMk contDiffAt_id)
      have hΔs_at := ((D.hΔs_smooth (θ₀, (F1 (u₀, D.h u₀)).1, (F1 (u₀, D.h u₀)).2) hs_ioo').contDiffAt
        (hΩ_open.mem_nhds hs_ioo')).comp _ (contDiffAt_const.prodMk contDiffAt_id)
      exact ((contDiffAt_fst.add hΔφ_at).prodMk ((contDiffAt_const (c := (1 : ℝ))).div
        (((contDiffAt_const (c := 2 * (D.N : ℝ))).add contDiffAt_snd).add hΔs_at) (by
          have := (D.hΔs_in_ioo (θ := θ₀) (x := (F1 (u₀, D.h u₀)).1)
            ⟨lt_trans D.hs_lo_δ hs_in.1, lt_trans hs_in.2 D.hs_hi_δ⟩).1
          dsimp only [Function.comp_def]; linarith [D.h2N_pos]))).differentiableAt (by simp)
    rw [hG_eq, fderiv_comp (u₀, D.h u₀) hF2_diff hF1_diff]
    exact (hDF2_inj θ₀ (F1 (u₀, D.h u₀)).1 (F1 (u₀, D.h u₀)).2 hs_in).comp (hDF1_inj θ₀ hθ₀ u₀)
  let slope_fn : ℝ × ℝ → ℝ := fun q =>
    let L := fderiv ℝ (G_map q.1) (q.2, D.h q.2)
    let a := (L (1, 0)).1; let c := (L (1, 0)).2
    let b := (L (0, 1)).1; let d := (L (0, 1)).2
    |(a + deriv D.h q.2 * b) / (a * d - b * c)|
  have hdet_ne : ∀ q : ℝ × ℝ, q.1 ∈ Icc (0 : ℝ) (2 * Real.pi) →
      let L := fderiv ℝ (G_map q.1) (q.2, D.h q.2)
      (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 ≠ 0 := by
    intro q hq1
    dsimp only
    set L := fderiv ℝ (G_map q.1) (q.2, D.h q.2)
    set a := (L (1, 0)).1; set c := (L (1, 0)).2; set b := (L (0, 1)).1; set d := (L (0, 1)).2
    intro h0
    have hL_apply : ∀ v : ℝ × ℝ, L v = (a * v.1 + b * v.2, c * v.1 + d * v.2) := fun v => by
      have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hv, map_add, map_smul, map_smul]
      ext <;> simp [a, b, c, d] <;> ring
    by_cases ha : a = 0 ∧ c = 0
    · have h1 := hDG_inj q.1 hq1 q.2 (by rw [hL_apply, hL_apply]; ext <;> simp [ha.1, ha.2] : L (1, 0) = L (0, 0))
      have := congrArg Prod.fst h1; norm_num at this
    · have h1 := hDG_inj q.1 hq1 q.2 (by rw [hL_apply, hL_apply]; ext <;> simp <;> linarith : L (-d, c) = L (0, 0))
      have h2 := hDG_inj q.1 hq1 q.2 (by rw [hL_apply, hL_apply]; ext <;> simp <;> linarith : L (-b, a) = L (0, 0))
      exact ha ⟨congrArg Prod.snd h2, congrArg Prod.snd h1⟩
  let R_rect : Set (ℝ × ℝ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1
  have hslope_cont : ContinuousOn slope_fn R_rect := by
    have hfd3_cont : ContinuousOn
        (fderiv ℝ (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2))) Ω_in :=
      hφr_cd.continuousOn_fderiv_of_isOpen hΩ_in_open (by simp)
    have hmap : Continuous (fun q : ℝ × ℝ => (q.1, q.2, D.h q.2)) :=
      continuous_fst.prodMk (continuous_snd.prodMk (D.hh_smooth.continuous.comp continuous_snd))
    have hfd3_q : ContinuousOn (fun q : ℝ × ℝ =>
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2)) (q.1, q.2, D.h q.2)) R_rect :=
      hfd3_cont.comp hmap.continuousOn fun q hq => ⟨hIcc_in_Ioo3 q.1 hq.1, D.hh_mem q.2⟩
    have hL_eq : ∀ (q : ℝ × ℝ), q ∈ R_rect → ∀ (v : ℝ × ℝ), fderiv ℝ (G_map q.1) (q.2, D.h q.2) v =
        fderiv ℝ (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2))
          (q.1, q.2, D.h q.2) (0, v.1, v.2) := by
      intro q hq v
      have hmem_in : (q.1, q.2, D.h q.2) ∈ Ω_in := ⟨hIcc_in_Ioo3 q.1 hq.1, D.hh_mem q.2⟩
      have hdiff3 := (hφr_cd.differentiableOn (by simp) (q.1, q.2, D.h q.2) hmem_in).differentiableAt
        (hΩ_in_open.mem_nhds hmem_in)
      have hinj_cd : HasFDerivAt (fun x : ℝ × ℝ => (q.1, x.1, x.2))
          ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) (q.2, D.h q.2) :=
        (hasFDerivAt_const q.1 (q.2, D.h q.2)).prodMk (hasFDerivAt_id (q.2, D.h q.2))
      have hc := hdiff3.hasFDerivAt.comp (q.2, D.h q.2) hinj_cd
      rw [show (fun p : ℝ × ℝ × ℝ => (D.φ_full p.1 p.2.1 p.2.2, D.r_full p.1 p.2.1 p.2.2)) ∘
          (fun x : ℝ × ℝ => (q.1, x.1, x.2)) = G_map q.1 from rfl] at hc
      rw [hc.fderiv]; rfl
    have heval10 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (G_map q.1) (q.2, D.h q.2) (1, 0)) R_rect := by
      refine (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hfd3_q.prodMk continuousOn_const)).congr fun q hq => hL_eq q hq (1, 0)
    have heval01 : ContinuousOn (fun q : ℝ × ℝ => fderiv ℝ (G_map q.1) (q.2, D.h q.2) (0, 1)) R_rect := by
      refine (isBoundedBilinearMap_apply.continuous.comp_continuousOn
        (hfd3_q.prodMk continuousOn_const)).congr fun q hq => hL_eq q hq (0, 1)
    have hdh_cont : ContinuousOn (fun q : ℝ × ℝ => deriv D.h q.2) R_rect :=
      (((D.hh_smooth.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl).comp continuous_snd).continuousOn
    have ha_c := continuous_fst.comp_continuousOn heval10
    have hc_c := continuous_snd.comp_continuousOn heval10
    have hb_c := continuous_fst.comp_continuousOn heval01
    have hd_c := continuous_snd.comp_continuousOn heval01
    exact ((ha_c.add (hdh_cont.mul hb_c)).div ((ha_c.mul hd_c).sub (hb_c.mul hc_c)) fun q hq => hdet_ne q hq.1).abs
  have hrect : IsCompact R_rect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C_init0, hC_init0⟩ := hrect.exists_bound_of_continuousOn hslope_cont
  let C_init : ℝ := max C_init0 0 + 1
  have hC_init_pos : 0 < C_init := by positivity
  have hslope_per : ∀ (θ₀ : ℝ), θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) → ∀ (u₀ : ℝ) (k : ℤ),
      slope_fn (θ₀, u₀ + (k : ℝ)) = slope_fn (θ₀, u₀) := by
    intro θ₀ hθ₀ u₀ k
    have hθ₀_le : |θ₀| ≤ 3 * Real.pi := (abs_lt.mpr (hIcc_in_Ioo3 θ₀ hθ₀)).le
    have hG_shift : ∀ᶠ x : ℝ × ℝ in 𝓝 (u₀, D.h u₀),
        G_map θ₀ (x.1 + (k : ℝ), x.2) = (G_map θ₀ x) + (2 * Real.pi * (k : ℝ), 0) := by
      filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds (D.hh_mem u₀))] with x hx
      have hx' : x.2 ∈ Icc D.s₁ D.s₂ := Ioo_subset_Icc_self hx
      have harg : 2 * Real.pi * (x.1 + (k : ℝ)) = 2 * Real.pi * x.1 + 2 * Real.pi * (k : ℝ) := by ring
      have ⟨hx_s, hs_s⟩ := D.hsol_equiv_int (θ := θ₀) (x₀ := 2 * Real.pi * x.1) hθ₀_le hx' k
      have hs_m := D.hsol_mem θ₀ (2 * Real.pi * x.1) x.2 hθ₀_le hx'
      have hΔ1 := periodic_int_add_two_pi (f := fun a => D.Δφ θ₀ a _) (fun a => (D.hΔ_per θ₀ a _ hs_m).2.1)
        (D.x_sol θ₀ (2 * Real.pi * x.1) x.2) k
      have hΔ2 := periodic_int_add_two_pi (f := fun a => D.Δs θ₀ a _) (fun a => (D.hΔ_per θ₀ a _ hs_m).2.2.2)
        (D.x_sol θ₀ (2 * Real.pi * x.1) x.2) k
      ext
      · dsimp only [G_map, φ_full, Prod.fst_add]; rw [harg, hx_s, hs_s, hΔ1]; ring
      · dsimp only [G_map, r_full, Prod.snd_add]; rw [harg, hx_s, hs_s, hΔ2, add_zero]
    have hfd_eq : fderiv ℝ (G_map θ₀) (u₀ + (k : ℝ), D.h (u₀ + (k : ℝ))) = fderiv ℝ (G_map θ₀) (u₀, D.h u₀) := by
      rw [periodic_add_int D.hh_per u₀ k]
      have h1 : (fun x : ℝ × ℝ => G_map θ₀ (x + ((k : ℝ), 0))) =ᶠ[𝓝 (u₀, D.h u₀)]
          (fun x : ℝ × ℝ => G_map θ₀ x + (2 * Real.pi * (k : ℝ), 0)) := by
        filter_upwards [hG_shift] with x hx
        simpa [Prod.add_def] using hx
      have h2 : fderiv ℝ (fun x : ℝ × ℝ => G_map θ₀ (x + ((k : ℝ), 0))) (u₀, D.h u₀) =
          fderiv ℝ (fun x : ℝ × ℝ => G_map θ₀ x + (2 * Real.pi * (k : ℝ), 0)) (u₀, D.h u₀) := h1.fderiv_eq
      rw [fderiv_comp_add_right, show (u₀, D.h u₀) + ((k : ℝ), 0) = (u₀ + (k : ℝ), D.h u₀) by ext <;> simp] at h2
      have h3 : fderiv ℝ (fun x : ℝ × ℝ => G_map θ₀ x + (2 * Real.pi * (k : ℝ), 0)) (u₀, D.h u₀) =
          fderiv ℝ (G_map θ₀) (u₀, D.h u₀) := fderiv_add_const _
      exact h2.trans h3
    have hdh_eq : deriv D.h (u₀ + (k : ℝ)) = deriv D.h u₀ := by
      have hfun : (fun u => D.h (u + (k : ℝ))) = D.h := funext fun u => periodic_add_int D.hh_per u k
      have := congrArg (fun f => deriv f u₀) hfun
      simpa [deriv_comp_add_const] using this
    dsimp only [slope_fn]
    rw [hfd_eq, hdh_eq]
  refine ⟨C_init, C_end, hC_init_pos, hC_end_pos, hC_end_bd, fun θ₀ hθ₀ φ₀ => ?_⟩
  have hθ₀_ioo := hIcc_in_Ioo3 θ₀ hθ₀
  have hθ₀_lt : |θ₀| < 3 * Real.pi := abs_lt.mpr hθ₀_ioo
  set u₀ := D.u_inv θ₀ φ₀
  set L := fderiv ℝ (G_map θ₀) (u₀, D.h u₀)
  let L_cle := continuousLinearEquiv_of_injective_prod L (hDG_inj θ₀ hθ₀ u₀)
  have hG_cd : ContDiffAt ℝ ∞ (G_map θ₀) (u₀, D.h u₀) :=
    ((hφr_cd (θ₀, u₀, D.h u₀) ⟨hθ₀_ioo, D.hh_mem u₀⟩).contDiffAt
      (hΩ_in_open.mem_nhds ⟨hθ₀_ioo, D.hh_mem u₀⟩)).comp (u₀, D.h u₀)
      (contDiffAt_const.prodMk contDiffAt_id)
  have hG_fd : HasFDerivAt (G_map θ₀) (L_cle : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u₀, D.h u₀) :=
    (hG_cd.differentiableAt (by simp)).hasFDerivAt
  have hloc := hG_cd.to_localInverse hG_fd (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  let G_inv := hG_cd.localInverse hG_fd (by simp)
  have hG_val : G_map θ₀ (u₀, D.h u₀) = (φ₀, D.collarGraphR (θ₀, φ₀)) :=
    Prod.ext (D.φ_graph_u_inv hθ₀_lt φ₀) (D.collarGraphR_eq_loc_Icc hθ₀ φ₀).symm
  let u_c : ℝ → ℝ := fun ε => (G_inv (φ₀, D.collarGraphR (θ₀, φ₀) + ε)).1
  let s_c : ℝ → ℝ := fun ε => (G_inv (φ₀, D.collarGraphR (θ₀, φ₀) + ε)).2
  have hinv0 : G_inv (φ₀, D.collarGraphR (θ₀, φ₀)) = (u₀, D.h u₀) := by
    rw [← hG_val]
    exact hG_cd.localInverse_apply_image hG_fd (by simp)
  have hu0 : u_c 0 = u₀ := by dsimp only [u_c]; rw [add_zero, hinv0]
  have hs0 : s_c 0 = D.h u₀ := by dsimp only [s_c]; rw [add_zero, hinv0]
  refine ⟨u_c, s_c, hu0, hs0, ?_⟩
  have hG_inv_right : ∀ᶠ y in 𝓝 (φ₀, D.collarGraphR (θ₀, φ₀)), G_map θ₀ (G_inv y) = y := by
    rw [← hG_val]
    have hmem := hG_cd.image_mem_toOpenPartialHomeomorph_target hG_fd (by simp)
    filter_upwards [(hG_cd.toOpenPartialHomeomorph (G_map θ₀) hG_fd (by simp)).open_target.mem_nhds hmem] with y hy
    exact (hG_cd.toOpenPartialHomeomorph (G_map θ₀) hG_fd (by simp)).right_inv hy
  have hcurve_cont : ContinuousAt (fun ε : ℝ => (φ₀, D.collarGraphR (θ₀, φ₀) + ε)) 0 :=
    continuousAt_const.prodMk (continuousAt_const.add continuousAt_id)
  have hev_right : ∀ᶠ ε in 𝓝 (0 : ℝ), G_map θ₀ (u_c ε, s_c ε) = (φ₀, D.collarGraphR (θ₀, φ₀) + ε) := by
    have h := hcurve_cont.eventually (by simpa using hG_inv_right)
    filter_upwards [h] with ε hε; exact hε
  have hsc_cont : ContinuousAt s_c 0 := by
    have h1 : ContinuousAt G_inv (φ₀, D.collarGraphR (θ₀, φ₀) + 0) := by
      rw [add_zero, ← hG_val]; exact hloc.continuousAt
    have h2 : ContinuousAt (fun ε => G_inv (φ₀, D.collarGraphR (θ₀, φ₀) + ε)) 0 :=
      ContinuousAt.comp h1 hcurve_cont
    exact continuousAt_snd.comp h2
  have hev_strip : ∀ᶠ ε in 𝓝 (0 : ℝ), s_c ε ∈ Ioo D.s₁ D.s₂ :=
    hsc_cont.eventually (isOpen_Ioo.mem_nhds (by rw [hs0]; exact D.hh_mem u₀))
  -- Compute derivative of f(ε) = s_c ε - h (u_c ε) at ε = 0 and bound by slope_fn (θ₀, u₀) < C_init!
  have hGinv_diff : DifferentiableAt ℝ G_inv (φ₀, D.collarGraphR (θ₀, φ₀)) := by
    rw [← hG_val]; exact hloc.differentiableAt (by simp)
  have hGinv_fd : HasFDerivAt G_inv (L_cle.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (φ₀, D.collarGraphR (θ₀, φ₀)) := by
    have hG_at : HasFDerivAt (G_map θ₀) (L_cle : ℝ × ℝ →L[ℝ] ℝ × ℝ) (G_inv (φ₀, D.collarGraphR (θ₀, φ₀))) := by
      rw [hinv0]; exact hG_fd
    have hcomp := hG_at.comp (φ₀, D.collarGraphR (θ₀, φ₀)) hGinv_diff.hasFDerivAt
    have hid : HasFDerivAt (fun y => G_map θ₀ (G_inv y)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (φ₀, D.collarGraphR (θ₀, φ₀)) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq hG_inv_right
    have heq := hcomp.unique hid
    have hfd_eq : fderiv ℝ G_inv (φ₀, D.collarGraphR (θ₀, φ₀)) = (L_cle.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      ext
      · have h1 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => (L_cle.symm (M (1, 0))).1) heq
        simpa using h1
      · have h1 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => (L_cle.symm (M (1, 0))).2) heq
        simpa using h1
      · have h1 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => (L_cle.symm (M (0, 1))).1) heq
        simpa using h1
      · have h1 := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ × ℝ => (L_cle.symm (M (0, 1))).2) heq
        simpa using h1
    rw [← hfd_eq]; exact hGinv_diff.hasFDerivAt
  have hl_ε2 : HasDerivAt (fun ε : ℝ => D.collarGraphR (θ₀, φ₀) + ε) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (D.collarGraphR (θ₀, φ₀))
  have hl_ε : HasDerivAt (fun ε : ℝ => (φ₀, D.collarGraphR (θ₀, φ₀) + ε)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) φ₀).prodMk hl_ε2
  have hGinv_at : HasFDerivAt G_inv (L_cle.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) (φ₀, D.collarGraphR (θ₀, φ₀) + 0) := by
    simpa using hGinv_fd
  have hd_us : HasDerivAt (fun ε => (u_c ε, s_c ε)) (L_cle.symm (0, 1)) 0 := by
    simpa [Function.comp_def, u_c, s_c] using hGinv_at.comp_hasDerivAt 0 hl_ε
  have hd_u : HasDerivAt u_c (L_cle.symm (0, 1)).1 0 := by
    simpa [Function.comp_def] using (hasFDerivAt_fst (p := (u_c 0, s_c 0))).comp_hasDerivAt 0 hd_us
  have hd_s : HasDerivAt s_c (L_cle.symm (0, 1)).2 0 := by
    simpa [Function.comp_def] using (hasFDerivAt_snd (p := (u_c 0, s_c 0))).comp_hasDerivAt 0 hd_us
  have hd_hu : HasDerivAt (fun ε => D.h (u_c ε)) (deriv D.h u₀ * (L_cle.symm (0, 1)).1) 0 := by
    have hh_at : HasDerivAt D.h (deriv D.h u₀) (u_c 0) := by
      rw [hu0]; exact (D.hh_smooth.differentiable (by simp) u₀).hasDerivAt
    simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) hh_at hd_u
  have hd_diff : HasDerivAt (fun ε => s_c ε - D.h (u_c ε))
      ((L_cle.symm (0, 1)).2 - deriv D.h u₀ * (L_cle.symm (0, 1)).1) 0 := hd_s.sub hd_hu
  have hderiv_val : |(L_cle.symm (0, 1)).2 - deriv D.h u₀ * (L_cle.symm (0, 1)).1| = slope_fn (θ₀, u₀) := by
    set det := (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2
    have hdet : det ≠ 0 := hdet_ne (θ₀, u₀) hθ₀
    have hsymm_eq : L_cle.symm (0, 1) = (-(L (0, 1)).1 / det, (L (1, 0)).1 / det) := by
      apply L_cle.injective
      rw [L_cle.apply_symm_apply]
      symm
      change L (-(L (0, 1)).1 / det, (L (1, 0)).1 / det) = (0, 1)
      have hvec : (-(L (0, 1)).1 / det, (L (1, 0)).1 / det) =
          (-(L (0, 1)).1 / det) • ((1 : ℝ), (0 : ℝ)) + ((L (1, 0)).1 / det) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hvec, map_add, map_smul, map_smul]
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp [hdet]; dsimp only [det]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [hdet]; dsimp only [det]; ring
    have h1 : (L_cle.symm (0, 1)).1 = -(L (0, 1)).1 / det := congrArg Prod.fst hsymm_eq
    have h2 : (L_cle.symm (0, 1)).2 = (L (1, 0)).1 / det := congrArg Prod.snd hsymm_eq
    rw [h1, h2]; dsimp only [slope_fn, det]; congr 1; ring
  have hslope_lt : slope_fn (θ₀, u₀) < C_init := by
    let k : ℤ := ⌊u₀⌋; set u' := u₀ - (k : ℝ)
    have hu'_mem : u' ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u₀), le_of_lt (by linarith [Int.lt_floor_add_one u₀])⟩
    have heq : slope_fn (θ₀, u₀) = slope_fn (θ₀, u') := by
      rw [show u₀ = u' + (k : ℝ) by dsimp only [u']; ring, hslope_per θ₀ hθ₀]
    rw [heq]
    have hb := hC_init0 (θ₀, u') ⟨hθ₀, hu'_mem⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] at hb
    linarith [le_max_left C_init0 0]
  have hev_lip : ∀ᶠ ε in 𝓝 (0 : ℝ), |s_c ε - D.h (u_c ε)| ≤ C_init * |ε| := by
    have hgap : 0 < C_init - slope_fn (θ₀, u₀) := sub_pos.mpr hslope_lt
    have ho := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hd_diff) hgap)
    filter_upwards [ho] with ε hε
    simp only [sub_zero, hu0, hs0, sub_self, smul_eq_mul, Real.norm_eq_abs] at hε
    have htri := abs_sub_abs_le_abs_sub (s_c ε - D.h (u_c ε))
      (ε * ((L_cle.symm (0, 1)).2 - deriv D.h u₀ * (L_cle.symm (0, 1)).1))
    rw [abs_mul, hderiv_val] at htri
    linarith
  filter_upwards [hev_right, hev_strip, hev_lip] with ε h1 h2 h3
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1, Ioo_subset_Icc_self h2, h3⟩

/-- Forward glued collar flow helper (using ONLY `|θ| ≤ 3π` for `x_sol, s_sol`!):
Given forward strip invariance `hret_in`, for any `θ₀ ∈ Ico 0 (2π)`, `(u, s)` with `s ∈ Icc s₁ s₂`,
and `t ≥ 0` with `x := Ψ θ₀ φ₀ r_val ∈ U_f`, glues `stepF^[j] (u, s)` across all `2π`-turns for
`θ ≥ 0` and matches `Φ.flow t x` via one-sided uniqueness `ode_unique_Icc_left`. -/
private lemma exists_collar_flow_match_fwd
    {Φ : LocalFlowAlong chart.V M D.collarTorus.carrier}
    {w_min w_max : ℝ} (hw_min_pos : 0 < w_min)
    (hw_bd : ∀ θ φ r : ℝ,
      1 / (2 * (D.N : ℝ) + D.s_hi) ≤ r → r ≤ 1 / (2 * (D.N : ℝ) + D.s_lo) →
      w_min ≤ chart.W_speed θ φ r ∧ chart.W_speed θ φ r ≤ w_max)
    (hret_in : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂)
    {t : ℝ} (ht : 0 ≤ t) {U_f : Set (Euc n)}
    (hΦ0 : ∀ x ∈ U_f, Φ.flow 0 x = x)
    (hΦ_ode : ∀ x ∈ U_f, ∀ τ ∈ Icc (-(t + 1)) (t + 1),
      HasDerivAt (fun s => Φ.flow s x) (chart.V (Φ.flow τ x)) τ)
    {θ₀ φ₀ r_val u s : ℝ} (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) (hs : s ∈ Icc D.s₁ D.s₂)
    (hφ : D.φ_full θ₀ u s = φ₀) (hr : D.r_full θ₀ u s = r_val)
    (hx_in : chart.Ψ θ₀ φ₀ r_val ∈ U_f) :
    let stepF : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_ret q.1 q.2, D.S_ret q.1 q.2)
    ∃ θ_end : ℝ,
      θ₀ + w_min * t ≤ θ_end ∧
      let k : ℕ := Nat.floor (θ_end / (2 * Real.pi))
      let θ_rem : ℝ := θ_end - 2 * Real.pi * (k : ℝ)
      θ_rem ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      (stepF^[k] (u, s)).2 ∈ Icc D.s₁ D.s₂ ∧
      Φ.flow t (chart.Ψ θ₀ φ₀ r_val) =
        chart.Ψ θ_rem (D.φ_full θ_rem (stepF^[k] (u, s)).1 (stepF^[k] (u, s)).2)
          (D.r_full θ_rem (stepF^[k] (u, s)).1 (stepF^[k] (u, s)).2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let stepF : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_ret q.1 q.2, D.S_ret q.1 q.2)
  have hstep_mem : ∀ j : ℕ, (stepF^[j] (u, s)).2 ∈ Icc D.s₁ D.s₂ := fun j => by
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply']; exact hret_in _ _ ih
  let j_of : ℝ → ℕ := fun θ => Nat.floor (max 0 θ / (2 * Real.pi))
  let x_fwd : ℝ → ℝ := fun θ =>
    D.x_sol (θ - 2 * Real.pi * (j_of θ : ℝ)) (2 * Real.pi * (stepF^[j_of θ] (u, s)).1) (stepF^[j_of θ] (u, s)).2
  let s_fwd : ℝ → ℝ := fun θ =>
    D.s_sol (θ - 2 * Real.pi * (j_of θ : ℝ)) (2 * Real.pi * (stepF^[j_of θ] (u, s)).1) (stepF^[j_of θ] (u, s)).2
  let φ_fwd : ℝ → ℝ := fun θ => x_fwd θ + D.Δφ θ (x_fwd θ) (s_fwd θ)
  let r_fwd : ℝ → ℝ := fun θ => 1 / (2 * (D.N : ℝ) + s_fwd θ + D.Δs θ (x_fwd θ) (s_fwd θ))
  -- Around EVERY θ_a ≥ 0, (x_fwd, s_fwd) agrees on a neighborhood of θ_a with a single smooth branch!
  have hlocal_fwd : ∀ θ_a : ℝ, 0 ≤ θ_a →
      let j := Nat.floor (θ_a / (2 * Real.pi))
      (θ_a - 2 * Real.pi * (j : ℝ)) ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧
      ∀ᶠ θ in 𝓝 θ_a,
        x_fwd θ = D.x_sol (θ - 2 * Real.pi * (j : ℝ)) (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2 ∧
        s_fwd θ = D.s_sol (θ - 2 * Real.pi * (j : ℝ)) (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2 := by
    intro θ_a hθ_a
    dsimp only
    generalize hj_def : Nat.floor (θ_a / (2 * Real.pi)) = j
    have hj_lo : (j : ℝ) * (2 * Real.pi) ≤ θ_a := by
      rw [← hj_def]; exact (le_div_iff₀ h2pi_pos).mp (Nat.floor_le (div_nonneg hθ_a h2pi_pos.le))
    have hj_hi : θ_a < ((j : ℝ) + 1) * (2 * Real.pi) := by
      rw [← hj_def]; exact (div_lt_iff₀ h2pi_pos).mp (Nat.lt_floor_add_one (θ_a / (2 * Real.pi)))
    refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    rcases eq_or_lt_of_le hj_lo with hseam | hstrict
    · -- Seam θ_a = 2π j: use neighborhood Ioo (θ_a - π/2) (θ_a + π/2)
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : θ_a ∈ Ioo (θ_a - Real.pi / 2) (θ_a + Real.pi / 2))]
        with θ hθ
      by_cases hge : θ_a ≤ θ
      · have hj_eq : j_of θ = j := by
          dsimp only [j_of]
          rw [max_eq_right (le_trans hθ_a hge)]
          exact (Nat.floor_eq_iff (div_nonneg (le_trans hθ_a hge) h2pi_pos.le)).mpr
            ⟨(le_div_iff₀ h2pi_pos).mpr (by linarith), (div_lt_iff₀ h2pi_pos).mpr (by linarith [hθ.2, Real.pi_pos])⟩
        dsimp only [x_fwd, s_fwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
      · push Not at hge
        cases j with
        | zero =>
          have hj_eq : j_of θ = 0 := by
            dsimp only [j_of]
            have hθ0 : θ ≤ 0 := by simp at hseam; linarith
            rw [max_eq_left hθ0, zero_div, Nat.floor_zero]
          dsimp only [x_fwd, s_fwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
        | succ m =>
          have hθ_nn : 0 ≤ θ := by
            have h2pi_le : 2 * Real.pi ≤ θ_a := by
              rw [← hseam]
              nlinarith [show (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_pos m, Real.pi_pos]
            linarith [h2pi_le, hθ.1, Real.pi_pos]
          have hj_eq : j_of θ = m := by
            dsimp only [j_of]
            rw [max_eq_right hθ_nn]
            refine (Nat.floor_eq_iff (div_nonneg hθ_nn h2pi_pos.le)).mpr
              ⟨(le_div_iff₀ h2pi_pos).mpr ?_, (div_lt_iff₀ h2pi_pos).mpr ?_⟩
            · push_cast at hseam; linarith [hθ.1, Real.pi_pos]
            · push_cast at hseam ⊢; linarith
          dsimp only [x_fwd, s_fwd]; rw [hj_eq]
          set θ' := θ - 2 * Real.pi * ((m + 1 : ℕ) : ℝ)
          have harg : θ - 2 * Real.pi * (m : ℝ) = θ' + 2 * Real.pi * ((1 : ℤ) : ℝ) := by
            dsimp only [θ']; push_cast; ring
          have hθ'_le3 : |θ'| ≤ 3 * Real.pi := abs_le.mpr
            ⟨by dsimp only [θ']; linarith [hseam, hθ.1, Real.pi_pos],
             by dsimp only [θ']; linarith [hseam, hθ.2, Real.pi_pos]⟩
          have hθ'2_le3 : |θ' + 2 * Real.pi * ((1 : ℤ) : ℝ)| ≤ 3 * Real.pi := abs_le.mpr
            ⟨by dsimp only [θ']; push_cast at hseam ⊢; linarith [hseam, hθ.1, Real.pi_pos],
             by dsimp only [θ']; push_cast at hseam ⊢; linarith [hseam, hθ.2, Real.pi_pos]⟩
          have hret_m : D.s_sol (2 * Real.pi * ((1 : ℤ) : ℝ)) (2 * Real.pi * (stepF^[m] (u, s)).1)
              (stepF^[m] (u, s)).2 ∈ Icc D.s₁ D.s₂ := by
            simp only [Int.cast_one, mul_one]; exact hret_in _ _ (hstep_mem m)
          have hsh := D.hsol_shift_two_pi (hstep_mem m) (Or.inl rfl) hret_m hθ'_le3 hθ'2_le3
          have hX_eq : D.x_sol (2 * Real.pi * ((1 : ℤ) : ℝ)) (2 * Real.pi * (stepF^[m] (u, s)).1)
              (stepF^[m] (u, s)).2 = 2 * Real.pi * (stepF^[m + 1] (u, s)).1 := by
            rw [Function.iterate_succ_apply']; simp only [stepF, X_ret, Int.cast_one, mul_one]
            exact (mul_div_cancel₀ _ h2pi_pos.ne').symm
          have hS_eq : D.s_sol (2 * Real.pi * ((1 : ℤ) : ℝ)) (2 * Real.pi * (stepF^[m] (u, s)).1)
              (stepF^[m] (u, s)).2 = (stepF^[m + 1] (u, s)).2 := by
            rw [Function.iterate_succ_apply']; simp only [stepF, S_ret, Int.cast_one, mul_one]
          rw [harg, hsh.1, hsh.2, hX_eq, hS_eq]; exact ⟨rfl, rfl⟩
    · -- Interior 2π j < θ_a < 2π (j + 1): j_of is locally constant = j
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨hstrict, hj_hi⟩ : θ_a ∈ Ioo ((j : ℝ) * (2 * Real.pi)) (((j : ℝ) + 1) * (2 * Real.pi)))] with θ hθ
      have hθ_nn : 0 ≤ θ := le_trans (mul_nonneg (Nat.cast_nonneg j) h2pi_pos.le) hθ.1.le
      have hj_eq : j_of θ = j := by
        dsimp only [j_of]; rw [max_eq_right hθ_nn]
        exact (Nat.floor_eq_iff (div_nonneg hθ_nn h2pi_pos.le)).mpr
          ⟨(le_div_iff₀ h2pi_pos).mpr hθ.1.le, (div_lt_iff₀ h2pi_pos).mpr hθ.2⟩
      dsimp only [x_fwd, s_fwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
  have hs_fwd_mem : ∀ θ : ℝ, 0 ≤ θ → s_fwd θ ∈ Ioo D.s_lo D.s_hi := fun θ hθ => by
    dsimp only [s_fwd]
    have h1 := (hlocal_fwd θ hθ).1
    have hj_eq : j_of θ = Nat.floor (θ / (2 * Real.pi)) := by dsimp only [j_of]; rw [max_eq_right hθ]
    rw [hj_eq]
    exact D.hsol_mem _ _ _ (abs_lt.mpr h1).le (hstep_mem _)
  have hr_fwd_bds : ∀ θ : ℝ, 0 ≤ θ →
      1 / (2 * (D.N : ℝ) + D.s_hi) < r_fwd θ ∧ r_fwd θ < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
      0 < r_fwd θ ∧ r_fwd θ < 1 / 4 := fun θ hθ => by
    have hsm_in : s_fwd θ ∈ Ioo (D.s_lo + D.δ_s) (D.s_hi - D.δ_s) := by
      dsimp only [s_fwd]
      have h1 := (hlocal_fwd θ hθ).1
      have hj_eq : j_of θ = Nat.floor (θ / (2 * Real.pi)) := by dsimp only [j_of]; rw [max_eq_right hθ]
      rw [hj_eq]
      exact D.hsol_mem_inner _ _ _ (abs_lt.mpr h1).le (hstep_mem _)
    have h := D.hΔs_in_ioo (θ := θ) (x := x_fwd θ) hsm_in
    dsimp only [r_fwd]; rw [add_assoc]; exact D.r_of_s_bounds h
  have hxs_fwd_ode : ∀ θ : ℝ, 0 ≤ θ →
      HasDerivAt x_fwd (D.V_x θ (x_fwd θ) (s_fwd θ)) θ ∧
      HasDerivAt s_fwd (D.V_s θ (x_fwd θ) (s_fwd θ)) θ := by
    intro θ hθ
    obtain ⟨hθ'_in, hev⟩ := hlocal_fwd θ hθ
    set j := Nat.floor (θ / (2 * Real.pi))
    have hj_eq : j_of θ = j := by dsimp only [j_of]; rw [max_eq_right hθ]
    set θ' := θ - 2 * Real.pi * (j : ℝ)
    have hθ'_le3 : |θ'| ≤ 3 * Real.pi := (abs_lt.mpr hθ'_in).le
    have ⟨hdx, hds⟩ := D.hsol_ode (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2 (hstep_mem j) θ' hθ'_le3
    have hsh : HasDerivAt (fun τ : ℝ => τ - 2 * Real.pi * (j : ℝ)) 1 θ := by
      simpa using (hasDerivAt_id θ).sub_const (2 * Real.pi * (j : ℝ))
    have hsm : s_fwd θ ∈ Ioo D.s_lo D.s_hi := hs_fwd_mem θ hθ
    have hV_per : D.V_x θ' (x_fwd θ) (s_fwd θ) = D.V_x θ (x_fwd θ) (s_fwd θ) ∧
        D.V_s θ' (x_fwd θ) (s_fwd θ) = D.V_s θ (x_fwd θ) (s_fwd θ) := by
      have hθ_eq : θ = θ' + 2 * Real.pi * ((j : ℤ) : ℝ) := by push_cast; dsimp only [θ']; ring
      constructor
      · rw [show D.V_x θ (x_fwd θ) (s_fwd θ) = D.V_x (θ' + 2 * Real.pi * ((j : ℤ) : ℝ)) (x_fwd θ) (s_fwd θ) by rw [← hθ_eq]]
        exact (periodic_int_add_two_pi (f := fun a => D.V_x a (x_fwd θ) (s_fwd θ))
          (fun a => (D.hV_per a _ _ hsm).1) θ' (j : ℤ)).symm
      · rw [show D.V_s θ (x_fwd θ) (s_fwd θ) = D.V_s (θ' + 2 * Real.pi * ((j : ℤ) : ℝ)) (x_fwd θ) (s_fwd θ) by rw [← hθ_eq]]
        exact (periodic_int_add_two_pi (f := fun a => D.V_s a (x_fwd θ) (s_fwd θ))
          (fun a => (D.hV_per a _ _ hsm).2.2.1) θ' (j : ℤ)).symm
    have hx_ev : x_fwd =ᶠ[𝓝 θ] (fun τ => D.x_sol (τ - 2 * Real.pi * (j : ℝ))
        (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2) := by
      filter_upwards [hev] with τ hτ; exact hτ.1
    have hs_ev : s_fwd =ᶠ[𝓝 θ] (fun τ => D.s_sol (τ - 2 * Real.pi * (j : ℝ))
        (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2) := by
      filter_upwards [hev] with τ hτ; exact hτ.2
    have hdx' := (hdx.scomp θ hsh).congr_of_eventuallyEq hx_ev
    have hds' := (hds.scomp θ hsh).congr_of_eventuallyEq hs_ev
    have hx_eq : x_fwd θ = D.x_sol θ' (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2 := by
      dsimp only [x_fwd]; rw [hj_eq]
    have hs_eq : s_fwd θ = D.s_sol θ' (2 * Real.pi * (stepF^[j] (u, s)).1) (stepF^[j] (u, s)).2 := by
      dsimp only [s_fwd]; rw [hj_eq]
    refine ⟨hdx'.congr_deriv ?_, hds'.congr_deriv ?_⟩
    · simp only [one_smul]; rw [← hx_eq, ← hs_eq]; exact hV_per.1
    · simp only [one_smul]; rw [← hx_eq, ← hs_eq]; exact hV_per.2
  have hφr_fwd_ode : ∀ θ : ℝ, 0 ≤ θ →
      HasDerivAt φ_fwd (chart.F_φ θ (φ_fwd θ) (r_fwd θ)) θ ∧
      HasDerivAt r_fwd (chart.F_r θ (φ_fwd θ) (r_fwd θ)) θ := fun θ hθ =>
    D.hpush_ode (hs_fwd_mem θ hθ) (hxs_fwd_ode θ hθ).1 (hxs_fwd_ode θ hθ).2
  -- Build continuous clamped speed w_cl on ℝ matching W_speed(θ, φ_fwd θ, r_fwd θ) for all θ ≥ 0!
  let w_cl : ℝ → ℝ := fun θ =>
    chart.W_speed (max 0 θ) (φ_fwd (max 0 θ)) (r_fwd (max 0 θ))
  have hw_cont : Continuous w_cl := by
    have hφ_on : ContinuousOn φ_fwd (Ici 0) := fun θ hθ => (hφr_fwd_ode θ hθ).1.continuousAt.continuousWithinAt
    have hr_on : ContinuousOn r_fwd (Ici 0) := fun θ hθ => (hφr_fwd_ode θ hθ).2.continuousAt.continuousWithinAt
    have hmax_c : Continuous (fun θ : ℝ => max (0 : ℝ) θ) := continuous_const.max continuous_id
    have hφ_c : Continuous (fun θ => φ_fwd (max 0 θ)) := hφ_on.comp_continuous hmax_c (fun _ => le_max_left _ _)
    have hr_c : Continuous (fun θ => r_fwd (max 0 θ)) := hr_on.comp_continuous hmax_c (fun _ => le_max_left _ _)
    exact chart.hW_smooth.continuousOn.comp_continuous (hmax_c.prodMk (hφ_c.prodMk hr_c))
      fun θ => ⟨(hr_fwd_bds _ (le_max_left _ _)).2.2.1, (hr_fwd_bds _ (le_max_left _ _)).2.2.2⟩
  let m_fn : Euc 1 → ℝ := fun x => w_cl (x.ofLp 0)
  let γ₀ : ℝ → Euc 1 := fun a => WithLp.toLp 2 ![θ₀ + a]
  obtain ⟨σ, hσ0, hσ_d, _, _⟩ := exists_timeReparam_traj (m := m_fn) (γ := γ₀) hw_min_pos
    (hw_cont.comp (continuous_const.add continuous_id))
    (fun a => hw_bd _ _ _ (hr_fwd_bds _ (le_max_left _ _)).1.le (hr_fwd_bds _ (le_max_left _ _)).2.1.le)
  let θ_t : ℝ → ℝ := fun τ => θ₀ + σ τ
  have hθt0 : θ_t 0 = θ₀ := by simp [θ_t, hσ0]
  have hθt_d : ∀ τ, HasDerivAt θ_t (w_cl (θ_t τ)) τ := fun τ =>
    ((hσ_d τ).const_add θ₀).congr_deriv (by simp [m_fn, γ₀, θ_t])
  have hgrow : ∀ a b : ℝ, a ≤ b → w_min * (b - a) ≤ θ_t b - θ_t a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : Continuous θ_t := continuous_iff_continuousAt.mpr fun τ => (hθt_d τ).continuousAt
      have hdiff : Differentiable ℝ θ_t := fun τ => (hθt_d τ).differentiableAt
      obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope θ_t hlt hcont.continuousOn hdiff.differentiableOn
      have h1 : w_min ≤ deriv θ_t ξ := by
        rw [(hθt_d ξ).deriv]; exact (hw_bd _ _ _ (hr_fwd_bds _ (le_max_left _ _)).1.le (hr_fwd_bds _ (le_max_left _ _)).2.1.le).1
      rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
  have hθt_ge : ∀ τ, 0 ≤ τ → θ₀ + w_min * τ ≤ θ_t τ := fun τ hτ => by
    have h := hgrow 0 τ hτ; rw [hθt0] at h; linarith
  have hη_ode : ∀ τ ∈ Icc 0 t,
      HasDerivAt (fun a => chart.Ψ (θ_t a) (φ_fwd (θ_t a)) (r_fwd (θ_t a)))
        (chart.V (chart.Ψ (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ)))) τ := by
    intro τ hτ
    have hθ_nn : 0 ≤ θ_t τ := by linarith [hθt_ge τ hτ.1, hθ₀.1, mul_nonneg hw_min_pos.le hτ.1]
    have hθ_d' : HasDerivAt θ_t (chart.W_speed (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ))) τ := by
      have h := hθt_d τ; dsimp only [w_cl] at h; rwa [max_eq_right hθ_nn] at h
    have ⟨hdφ_θ, hdr_θ⟩ := hφr_fwd_ode (θ_t τ) hθ_nn
    have hdφ : HasDerivAt (fun a => φ_fwd (θ_t a))
        (chart.W_speed (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ)) *
          chart.F_φ (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ))) τ :=
      (hdφ_θ.scomp τ hθ_d').congr_deriv (by ring)
    have hdr : HasDerivAt (fun a => r_fwd (θ_t a))
        (chart.W_speed (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ)) *
          chart.F_r (θ_t τ) (φ_fwd (θ_t τ)) (r_fwd (θ_t τ))) τ :=
      (hdr_θ.scomp τ hθ_d').congr_deriv (by ring)
    exact chart.hode (hr_fwd_bds _ hθ_nn).2.2.1 (hr_fwd_bds _ hθ_nn).2.2.2 hθ_d' hdφ hdr
  have hinit : Φ.flow 0 (chart.Ψ θ₀ φ₀ r_val) = chart.Ψ (θ_t 0) (φ_fwd (θ_t 0)) (r_fwd (θ_t 0)) := by
    rw [hΦ0 _ hx_in, hθt0]
    have hj0 : j_of θ₀ = 0 := by
      dsimp only [j_of]; rw [max_eq_right hθ₀.1]
      exact (Nat.floor_eq_iff (div_nonneg hθ₀.1 h2pi_pos.le)).mpr
        ⟨by simp [div_nonneg hθ₀.1 h2pi_pos.le], by
          simp only [Nat.cast_zero, zero_add]
          exact (div_lt_iff₀ h2pi_pos).mpr (by linarith [hθ₀.2])⟩
    have hφ0 : φ_fwd θ₀ = φ₀ := by dsimp only [φ_fwd, x_fwd, s_fwd]; rw [hj0]; simpa [φ_full] using hφ
    have hr0 : r_fwd θ₀ = r_val := by dsimp only [r_fwd, x_fwd, s_fwd]; rw [hj0]; simpa [r_full] using hr
    rw [hφ0, hr0]
  have hmatch := ode_unique_Icc_left isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn ht
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun τ hτ => hΦ_ode _ hx_in τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    hη_ode hinit t ⟨ht, le_rfl⟩
  -- Rewrite Ψ (θ_t t) (φ_fwd (θ_t t)) (r_fwd (θ_t t)) into Ψ θ_rem (φ_full θ_rem uk sk) (r_full θ_rem uk sk)!
  refine ⟨θ_t t, hθt_ge t ht, ?_⟩
  have hθ_nn : 0 ≤ θ_t t := by linarith [hθt_ge t ht, hθ₀.1, mul_nonneg hw_min_pos.le ht]
  let k : ℕ := Nat.floor (θ_t t / (2 * Real.pi))
  set θ_rem : ℝ := θ_t t - 2 * Real.pi * (k : ℝ)
  have hθ_rem_mem : θ_rem ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi_pos).mp (Nat.floor_le (div_nonneg hθ_nn h2pi_pos.le)); dsimp only [θ_rem, k]; linarith,
     by have := (div_lt_iff₀ h2pi_pos).mp (Nat.lt_floor_add_one (θ_t t / (2 * Real.pi))); dsimp only [θ_rem, k]; linarith⟩
  refine ⟨hθ_rem_mem, hstep_mem k, ?_⟩
  rw [hmatch]
  have hjk : j_of (θ_t t) = k := by dsimp only [j_of, k]; rw [max_eq_right hθ_nn]
  have hθ_split : θ_t t = θ_rem + 2 * Real.pi * ((k : ℤ) : ℝ) := by push_cast; dsimp only [θ_rem]; ring
  have hsm := hs_fwd_mem (θ_t t) hθ_nn
  set xend := x_fwd (θ_t t)
  set send := s_fwd (θ_t t)
  have hΔ_per : D.Δφ (θ_t t) xend send = D.Δφ θ_rem xend send ∧
      D.Δs (θ_t t) xend send = D.Δs θ_rem xend send := by
    constructor
    · rw [show D.Δφ (θ_t t) xend send = D.Δφ (θ_rem + 2 * Real.pi * ((k : ℤ) : ℝ)) xend send by rw [← hθ_split]]
      exact periodic_int_add_two_pi (f := fun a => D.Δφ a xend send) (fun a => (D.hΔ_per a xend send hsm).1) θ_rem (k : ℤ)
    · rw [show D.Δs (θ_t t) xend send = D.Δs (θ_rem + 2 * Real.pi * ((k : ℤ) : ℝ)) xend send by rw [← hθ_split]]
      exact periodic_int_add_two_pi (f := fun a => D.Δs a xend send) (fun a => (D.hΔ_per a xend send hsm).2.2.1) θ_rem (k : ℤ)
  have hφk : φ_fwd (θ_t t) = D.φ_full θ_rem (stepF^[k] (u, s)).1 (stepF^[k] (u, s)).2 := by
    dsimp only [φ_fwd]; rw [hΔ_per.1]; dsimp only [xend, send, x_fwd, s_fwd, φ_full]; rw [hjk]
  have hrk : r_fwd (θ_t t) = D.r_full θ_rem (stepF^[k] (u, s)).1 (stepF^[k] (u, s)).2 := by
    dsimp only [r_fwd]; rw [hΔ_per.2]; dsimp only [xend, send, x_fwd, s_fwd, r_full]; rw [hjk]
  conv_lhs => rw [hφk, hrk, hθ_split]
  simpa using chart.hΨ_per_int θ_rem _ _ (k : ℤ) 0

/-- Backward glued collar flow helper (using ONLY `|θ| ≤ 3π` for `x_sol, s_sol`!):
Given backward strip invariance `hret_bwd_in`, for any `θ₀ ∈ Ico 0 (2π)`, `(u, s)` with `s ∈ Icc s₁ s₂`,
and `t ≥ 0` with `x := Ψ θ₀ φ₀ r_val ∈ U_f`, glues `stepB^[j] (u, s)` across all backward `2π`-turns
for `θ ≤ 2π` and matches `Φ.flow (-t) x` via one-sided uniqueness `ode_unique_Icc_right`. -/
private lemma exists_collar_flow_match_bwd
    {Φ : LocalFlowAlong chart.V M D.collarTorus.carrier}
    {w_min w_max : ℝ} (hw_min_pos : 0 < w_min)
    (hw_bd : ∀ θ φ r : ℝ,
      1 / (2 * (D.N : ℝ) + D.s_hi) ≤ r → r ≤ 1 / (2 * (D.N : ℝ) + D.s_lo) →
      w_min ≤ chart.W_speed θ φ r ∧ chart.W_speed θ φ r ≤ w_max)
    (hret_bwd_in : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂)
    {t : ℝ} (ht : 0 ≤ t) {U_f : Set (Euc n)}
    (hΦ0 : ∀ x ∈ U_f, Φ.flow 0 x = x)
    (hΦ_ode : ∀ x ∈ U_f, ∀ τ ∈ Icc (-(t + 1)) (t + 1),
      HasDerivAt (fun s => Φ.flow s x) (chart.V (Φ.flow τ x)) τ)
    {θ₀ φ₀ r_val u s : ℝ} (hθ₀ : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi)) (hs : s ∈ Icc D.s₁ D.s₂)
    (hφ : D.φ_full θ₀ u s = φ₀) (hr : D.r_full θ₀ u s = r_val)
    (hx_in : chart.Ψ θ₀ φ₀ r_val ∈ U_f) :
    let stepB : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_bwd q.1 q.2, D.S_bwd q.1 q.2)
    ∃ θ_end : ℝ,
      θ_end ≤ θ₀ - w_min * t ∧
      let k : ℕ := Int.toNat (-⌊θ_end / (2 * Real.pi)⌋)
      let θ_rem : ℝ := θ_end + 2 * Real.pi * (k : ℝ)
      θ_rem ∈ Icc (0 : ℝ) (2 * Real.pi) ∧
      (stepB^[k] (u, s)).2 ∈ Icc D.s₁ D.s₂ ∧
      Φ.flow (-t) (chart.Ψ θ₀ φ₀ r_val) =
        chart.Ψ θ_rem (D.φ_full θ_rem (stepB^[k] (u, s)).1 (stepB^[k] (u, s)).2)
          (D.r_full θ_rem (stepB^[k] (u, s)).1 (stepB^[k] (u, s)).2) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let stepB : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_bwd q.1 q.2, D.S_bwd q.1 q.2)
  have hstep_mem : ∀ j : ℕ, (stepB^[j] (u, s)).2 ∈ Icc D.s₁ D.s₂ := fun j => by
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply']; exact hret_bwd_in _ _ ih
  let j_of : ℝ → ℕ := fun θ => Int.toNat (-⌊θ / (2 * Real.pi)⌋)
  let x_bwd : ℝ → ℝ := fun θ =>
    D.x_sol (θ + 2 * Real.pi * (j_of θ : ℝ)) (2 * Real.pi * (stepB^[j_of θ] (u, s)).1) (stepB^[j_of θ] (u, s)).2
  let s_bwd : ℝ → ℝ := fun θ =>
    D.s_sol (θ + 2 * Real.pi * (j_of θ : ℝ)) (2 * Real.pi * (stepB^[j_of θ] (u, s)).1) (stepB^[j_of θ] (u, s)).2
  let φ_bwd : ℝ → ℝ := fun θ => x_bwd θ + D.Δφ θ (x_bwd θ) (s_bwd θ)
  let r_bwd : ℝ → ℝ := fun θ => 1 / (2 * (D.N : ℝ) + s_bwd θ + D.Δs θ (x_bwd θ) (s_bwd θ))
  -- Helper: for θ ≤ 2π, θ + 2π (j_of θ) ∈ [0, 2π]!
  have hrem_bds : ∀ θ : ℝ, θ ≤ 2 * Real.pi → θ + 2 * Real.pi * (j_of θ : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    intro θ hθ
    let fl : ℤ := ⌊θ / (2 * Real.pi)⌋
    have h1 : (fl : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp (Int.floor_le _)
    have h2 : θ < ((fl : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one _)
    have hfl_le1 : fl ≤ 1 := by
      have h3 : (fl : ℝ) ≤ (1 : ℤ) := by
        push_cast; exact le_trans (Int.floor_le _) ((div_le_one h2pi_pos).mpr hθ)
      exact_mod_cast h3
    by_cases hfl0 : fl ≤ 0
    · have hk_eq : (j_of θ : ℤ) = -fl := Int.toNat_of_nonneg (by omega)
      have hk_r : (j_of θ : ℝ) = -(fl : ℝ) := by exact_mod_cast hk_eq
      rw [hk_r]; exact ⟨by linarith, by linarith⟩
    · have hfl1 : fl = 1 := by omega
      have hk0 : j_of θ = 0 := by dsimp only [j_of]; change (-fl).toNat = 0; rw [hfl1]; rfl
      have hθ_eq : θ = 2 * Real.pi := by rw [hfl1] at h1; push_cast at h1; linarith
      rw [hk0, hθ_eq]; simp [h2pi_pos.le]
  -- Around EVERY θ_a ≤ 2π, (x_bwd, s_bwd) agrees on a neighborhood of θ_a with a single smooth branch!
  have hlocal_bwd : ∀ θ_a : ℝ, θ_a ≤ 2 * Real.pi →
      let j := j_of θ_a
      (θ_a + 2 * Real.pi * (j : ℝ)) ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧
      ∀ᶠ θ in 𝓝 θ_a,
        x_bwd θ = D.x_sol (θ + 2 * Real.pi * (j : ℝ)) (2 * Real.pi * (stepB^[j] (u, s)).1) (stepB^[j] (u, s)).2 ∧
        s_bwd θ = D.s_sol (θ + 2 * Real.pi * (j : ℝ)) (2 * Real.pi * (stepB^[j] (u, s)).1) (stepB^[j] (u, s)).2 := by
    intro θ_a hθ_a
    let j := j_of θ_a
    have hrem := hrem_bds θ_a hθ_a
    refine ⟨⟨by linarith [hrem.1, Real.pi_pos], by linarith [hrem.2, Real.pi_pos]⟩, ?_⟩
    rcases eq_or_lt_of_le hrem.1 with hseam0 | hgt0
    · -- Seam θ_a + 2π j = 0, i.e., θ_a = -2π j
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : θ_a ∈ Ioo (θ_a - Real.pi / 2) (θ_a + Real.pi / 2))]
        with θ hθ
      by_cases hge : θ_a ≤ θ
      · have hfl : ⌊θ / (2 * Real.pi)⌋ = -(j : ℤ) := by
          rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
          push_cast; exact ⟨by linarith, by linarith [hθ.2, Real.pi_pos]⟩
        have hj_eq : j_of θ = j := by dsimp only [j_of]; rw [hfl, neg_neg]; exact Int.toNat_natCast j
        dsimp only [x_bwd, s_bwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
      · push Not at hge
        have hfl : ⌊θ / (2 * Real.pi)⌋ = -((j + 1 : ℕ) : ℤ) := by
          rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
          push_cast; exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith⟩
        have hj_eq : j_of θ = j + 1 := by dsimp only [j_of]; rw [hfl, neg_neg]; exact Int.toNat_natCast (j + 1)
        dsimp only [x_bwd, s_bwd]; rw [hj_eq]
        set ψ := θ + 2 * Real.pi * ((j + 1 : ℕ) : ℝ)
        have hψ_arg : θ + 2 * Real.pi * (j : ℝ) = ψ + 2 * Real.pi * ((-1 : ℤ) : ℝ) := by
          dsimp only [ψ]; push_cast; ring
        have hψ_le3 : |ψ| ≤ 3 * Real.pi := abs_le.mpr
          ⟨by dsimp only [ψ]; push_cast; linarith [hseam0, hθ.1, Real.pi_pos],
           by dsimp only [ψ]; push_cast; linarith [hseam0, hθ.2, Real.pi_pos]⟩
        have hψ2_le3 : |ψ + 2 * Real.pi * ((-1 : ℤ) : ℝ)| ≤ 3 * Real.pi := abs_le.mpr
          ⟨by dsimp only [ψ]; push_cast; linarith [hseam0, hθ.1, Real.pi_pos],
           by dsimp only [ψ]; push_cast; linarith [hseam0, hθ.2, Real.pi_pos]⟩
        have hret_m : D.s_sol (2 * Real.pi * ((-1 : ℤ) : ℝ)) (2 * Real.pi * (stepB^[j] (u, s)).1)
            (stepB^[j] (u, s)).2 ∈ Icc D.s₁ D.s₂ := by
          simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one]; exact hret_bwd_in _ _ (hstep_mem j)
        have hsh := D.hsol_shift_two_pi (hstep_mem j) (Or.inr rfl) hret_m hψ_le3 hψ2_le3
        have hX_eq : D.x_sol (2 * Real.pi * ((-1 : ℤ) : ℝ)) (2 * Real.pi * (stepB^[j] (u, s)).1)
            (stepB^[j] (u, s)).2 = 2 * Real.pi * (stepB^[j + 1] (u, s)).1 := by
          rw [Function.iterate_succ_apply']; simp only [stepB, X_bwd, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
          exact (mul_div_cancel₀ _ h2pi_pos.ne').symm
        have hS_eq : D.s_sol (2 * Real.pi * ((-1 : ℤ) : ℝ)) (2 * Real.pi * (stepB^[j] (u, s)).1)
            (stepB^[j] (u, s)).2 = (stepB^[j + 1] (u, s)).2 := by
          rw [Function.iterate_succ_apply']; simp only [stepB, S_bwd, Int.cast_neg, Int.cast_one, mul_neg, mul_one]
        rw [hψ_arg, hsh.1, hsh.2, hX_eq, hS_eq]; exact ⟨rfl, rfl⟩
    · rcases eq_or_lt_of_le hrem.2 with hseam2 | hlt2
      · -- Only possible when j = 0 and θ_a = 2π! On (3π/2, 5π/2), ⌊θ / (2π)⌋ ∈ {0, 1} so j_of θ = 0!
        have hj0 : j = 0 := by
          by_contra hne
          have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
          have hθ_val : θ_a / (2 * Real.pi) = ((1 - (j : ℤ) : ℤ) : ℝ) := by
            push_cast; rw [div_eq_iff h2pi_pos.ne']; dsimp only [j] at *; linarith [hseam2]
          have hfl : ⌊θ_a / (2 * Real.pi)⌋ = 1 - (j : ℤ) := by rw [hθ_val, Int.floor_intCast]
          have hj_eq : j = j - 1 := by
            have hdef : j = (-⌊θ_a / (2 * Real.pi)⌋).toNat := rfl
            rw [hfl] at hdef
            have hnn : (-(1 - (j : ℤ))).toNat = j - 1 := by omega
            exact hdef.trans hnn
          omega
        filter_upwards [isOpen_Ioo.mem_nhds
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ : θ_a ∈ Ioo (θ_a - Real.pi / 2) (θ_a + Real.pi / 2))]
          with θ hθ
        have hθ_pos : 0 ≤ θ := by
          have hseam2' : θ_a + 2 * Real.pi * (j : ℝ) = 2 * Real.pi := hseam2
          rw [hj0] at hseam2'; simp at hseam2'; linarith [hθ.1, Real.pi_pos]
        have hfl_nn : 0 ≤ ⌊θ / (2 * Real.pi)⌋ := Int.floor_nonneg.mpr (div_nonneg hθ_pos h2pi_pos.le)
        have hj_eq : j_of θ = j := by
          rw [hj0]; dsimp only [j_of]; exact Int.toNat_of_nonpos (by omega)
        dsimp only [x_bwd, s_bwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
      · -- Strict interior 0 < θ_a + 2π j < 2π: j_of is locally constant = j
        filter_upwards [isOpen_Ioo.mem_nhds
          (⟨by linarith, by linarith⟩ : θ_a ∈ Ioo (-(2 * Real.pi * (j : ℝ))) (2 * Real.pi - 2 * Real.pi * (j : ℝ)))]
          with θ hθ
        have hfl : ⌊θ / (2 * Real.pi)⌋ = -(j : ℤ) := by
          rw [Int.floor_eq_iff, le_div_iff₀ h2pi_pos, div_lt_iff₀ h2pi_pos]
          push_cast; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hj_eq : j_of θ = j := by dsimp only [j_of]; rw [hfl, neg_neg]; exact Int.toNat_natCast j
        dsimp only [x_bwd, s_bwd]; rw [hj_eq]; exact ⟨rfl, rfl⟩
  have hs_bwd_mem : ∀ θ : ℝ, θ ≤ 2 * Real.pi → s_bwd θ ∈ Ioo D.s_lo D.s_hi := fun θ hθ => by
    dsimp only [s_bwd]
    exact D.hsol_mem _ _ _ (abs_lt.mpr (hlocal_bwd θ hθ).1).le (hstep_mem _)
  have hr_bwd_bds : ∀ θ : ℝ, θ ≤ 2 * Real.pi →
      1 / (2 * (D.N : ℝ) + D.s_hi) < r_bwd θ ∧ r_bwd θ < 1 / (2 * (D.N : ℝ) + D.s_lo) ∧
      0 < r_bwd θ ∧ r_bwd θ < 1 / 4 := fun θ hθ => by
    have hsm_in : s_bwd θ ∈ Ioo (D.s_lo + D.δ_s) (D.s_hi - D.δ_s) := by
      dsimp only [s_bwd]
      exact D.hsol_mem_inner _ _ _ (abs_lt.mpr (hlocal_bwd θ hθ).1).le (hstep_mem _)
    have h := D.hΔs_in_ioo (θ := θ) (x := x_bwd θ) hsm_in
    dsimp only [r_bwd]; rw [add_assoc]; exact D.r_of_s_bounds h
  have hxs_bwd_ode : ∀ θ : ℝ, θ ≤ 2 * Real.pi →
      HasDerivAt x_bwd (D.V_x θ (x_bwd θ) (s_bwd θ)) θ ∧
      HasDerivAt s_bwd (D.V_s θ (x_bwd θ) (s_bwd θ)) θ := by
    intro θ hθ
    obtain ⟨hθ'_in, hev⟩ := hlocal_bwd θ hθ
    set j := j_of θ
    set θ' := θ + 2 * Real.pi * (j : ℝ)
    have hθ'_le3 : |θ'| ≤ 3 * Real.pi := (abs_lt.mpr hθ'_in).le
    have ⟨hdx, hds⟩ := D.hsol_ode (2 * Real.pi * (stepB^[j] (u, s)).1) (stepB^[j] (u, s)).2 (hstep_mem j) θ' hθ'_le3
    have hsh : HasDerivAt (fun τ : ℝ => τ + 2 * Real.pi * (j : ℝ)) 1 θ := by
      simpa using (hasDerivAt_id θ).add_const (2 * Real.pi * (j : ℝ))
    have hsm : s_bwd θ ∈ Ioo D.s_lo D.s_hi := hs_bwd_mem θ hθ
    have hV_per : D.V_x θ' (x_bwd θ) (s_bwd θ) = D.V_x θ (x_bwd θ) (s_bwd θ) ∧
        D.V_s θ' (x_bwd θ) (s_bwd θ) = D.V_s θ (x_bwd θ) (s_bwd θ) :=
      ⟨periodic_int_add_two_pi (f := fun a => D.V_x a (x_bwd θ) (s_bwd θ))
          (fun a => (D.hV_per a _ _ hsm).1) θ (j : ℤ),
        periodic_int_add_two_pi (f := fun a => D.V_s a (x_bwd θ) (s_bwd θ))
          (fun a => (D.hV_per a _ _ hsm).2.2.1) θ (j : ℤ)⟩
    have hx_ev : x_bwd =ᶠ[𝓝 θ] (fun τ => D.x_sol (τ + 2 * Real.pi * (j : ℝ))
        (2 * Real.pi * (stepB^[j] (u, s)).1) (stepB^[j] (u, s)).2) := by
      filter_upwards [hev] with τ hτ; exact hτ.1
    have hs_ev : s_bwd =ᶠ[𝓝 θ] (fun τ => D.s_sol (τ + 2 * Real.pi * (j : ℝ))
        (2 * Real.pi * (stepB^[j] (u, s)).1) (stepB^[j] (u, s)).2) := by
      filter_upwards [hev] with τ hτ; exact hτ.2
    have hdx' := (hdx.scomp θ hsh).congr_of_eventuallyEq hx_ev
    have hds' := (hds.scomp θ hsh).congr_of_eventuallyEq hs_ev
    refine ⟨hdx'.congr_deriv ?_, hds'.congr_deriv ?_⟩
    · simp only [one_smul]; change D.V_x θ' (x_bwd θ) (s_bwd θ) = _; exact hV_per.1
    · simp only [one_smul]; change D.V_s θ' (x_bwd θ) (s_bwd θ) = _; exact hV_per.2
  have hφr_bwd_ode : ∀ θ : ℝ, θ ≤ 2 * Real.pi →
      HasDerivAt φ_bwd (chart.F_φ θ (φ_bwd θ) (r_bwd θ)) θ ∧
      HasDerivAt r_bwd (chart.F_r θ (φ_bwd θ) (r_bwd θ)) θ := fun θ hθ =>
    D.hpush_ode (hs_bwd_mem θ hθ) (hxs_bwd_ode θ hθ).1 (hxs_bwd_ode θ hθ).2
  -- Build continuous clamped speed w_cl on ℝ matching W_speed(θ, φ_bwd θ, r_bwd θ) for all θ ≤ 2π!
  let w_cl : ℝ → ℝ := fun θ =>
    chart.W_speed (min (2 * Real.pi) θ) (φ_bwd (min (2 * Real.pi) θ)) (r_bwd (min (2 * Real.pi) θ))
  have hw_cont : Continuous w_cl := by
    have hφ_on : ContinuousOn φ_bwd (Iic (2 * Real.pi)) := fun θ hθ => (hφr_bwd_ode θ hθ).1.continuousAt.continuousWithinAt
    have hr_on : ContinuousOn r_bwd (Iic (2 * Real.pi)) := fun θ hθ => (hφr_bwd_ode θ hθ).2.continuousAt.continuousWithinAt
    have hmin_c : Continuous (fun θ : ℝ => min (2 * Real.pi) θ) := continuous_const.min continuous_id
    have hφ_c : Continuous (fun θ => φ_bwd (min (2 * Real.pi) θ)) := hφ_on.comp_continuous hmin_c (fun _ => min_le_left _ _)
    have hr_c : Continuous (fun θ => r_bwd (min (2 * Real.pi) θ)) := hr_on.comp_continuous hmin_c (fun _ => min_le_left _ _)
    exact chart.hW_smooth.continuousOn.comp_continuous (hmin_c.prodMk (hφ_c.prodMk hr_c))
      fun θ => ⟨(hr_bwd_bds _ (min_le_left _ _)).2.2.1, (hr_bwd_bds _ (min_le_left _ _)).2.2.2⟩
  let m_fn : Euc 1 → ℝ := fun x => w_cl (x.ofLp 0)
  let γ₀ : ℝ → Euc 1 := fun a => WithLp.toLp 2 ![θ₀ + a]
  obtain ⟨σ, hσ0, hσ_d, _, _⟩ := exists_timeReparam_traj (m := m_fn) (γ := γ₀) hw_min_pos
    (hw_cont.comp (continuous_const.add continuous_id))
    (fun a => hw_bd _ _ _ (hr_bwd_bds _ (min_le_left _ _)).1.le (hr_bwd_bds _ (min_le_left _ _)).2.1.le)
  let θ_t : ℝ → ℝ := fun τ => θ₀ + σ τ
  have hθt0 : θ_t 0 = θ₀ := by simp [θ_t, hσ0]
  have hθt_d : ∀ τ, HasDerivAt θ_t (w_cl (θ_t τ)) τ := fun τ =>
    ((hσ_d τ).const_add θ₀).congr_deriv (by simp [m_fn, γ₀, θ_t])
  have hgrow : ∀ a b : ℝ, a ≤ b → w_min * (b - a) ≤ θ_t b - θ_t a := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hcont : Continuous θ_t := continuous_iff_continuousAt.mpr fun τ => (hθt_d τ).continuousAt
      have hdiff : Differentiable ℝ θ_t := fun τ => (hθt_d τ).differentiableAt
      obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope θ_t hlt hcont.continuousOn hdiff.differentiableOn
      have h1 : w_min ≤ deriv θ_t ξ := by
        rw [(hθt_d ξ).deriv]; exact (hw_bd _ _ _ (hr_bwd_bds _ (min_le_left _ _)).1.le (hr_bwd_bds _ (min_le_left _ _)).2.1.le).1
      rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1; linarith
  have hθt_le : ∀ τ, τ ≤ 0 → θ_t τ ≤ θ₀ + w_min * τ := fun τ hτ => by
    have h := hgrow τ 0 hτ; rw [hθt0] at h; linarith
  have hη_ode : ∀ τ ∈ Icc (-t) 0,
      HasDerivAt (fun a => chart.Ψ (θ_t a) (φ_bwd (θ_t a)) (r_bwd (θ_t a)))
        (chart.V (chart.Ψ (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ)))) τ := by
    intro τ hτ
    have hθ_le2 : θ_t τ ≤ 2 * Real.pi := by
      linarith [hθt_le τ hτ.2, hθ₀.2, mul_nonpos_of_nonneg_of_nonpos hw_min_pos.le hτ.2]
    have hθ_d' : HasDerivAt θ_t (chart.W_speed (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ))) τ := by
      have h := hθt_d τ; dsimp only [w_cl] at h; rwa [min_eq_right hθ_le2] at h
    have ⟨hdφ_θ, hdr_θ⟩ := hφr_bwd_ode (θ_t τ) hθ_le2
    have hdφ : HasDerivAt (fun a => φ_bwd (θ_t a))
        (chart.W_speed (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ)) *
          chart.F_φ (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ))) τ :=
      (hdφ_θ.scomp τ hθ_d').congr_deriv (by ring)
    have hdr : HasDerivAt (fun a => r_bwd (θ_t a))
        (chart.W_speed (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ)) *
          chart.F_r (θ_t τ) (φ_bwd (θ_t τ)) (r_bwd (θ_t τ))) τ :=
      (hdr_θ.scomp τ hθ_d').congr_deriv (by ring)
    exact chart.hode (hr_bwd_bds _ hθ_le2).2.2.1 (hr_bwd_bds _ hθ_le2).2.2.2 hθ_d' hdφ hdr
  have hinit : Φ.flow 0 (chart.Ψ θ₀ φ₀ r_val) = chart.Ψ (θ_t 0) (φ_bwd (θ_t 0)) (r_bwd (θ_t 0)) := by
    rw [hΦ0 _ hx_in, hθt0]
    have hj0 : j_of θ₀ = 0 := by
      dsimp only [j_of]
      have hfl : ⌊θ₀ / (2 * Real.pi)⌋ = 0 := (Int.floor_eq_iff).mpr
        ⟨by simp [div_nonneg hθ₀.1 h2pi_pos.le], by
          rw [Int.cast_zero, zero_add, div_lt_iff₀ h2pi_pos]; linarith [hθ₀.2]⟩
      rw [hfl]; rfl
    have hφ0 : φ_bwd θ₀ = φ₀ := by dsimp only [φ_bwd, x_bwd, s_bwd]; rw [hj0]; simpa [φ_full] using hφ
    have hr0 : r_bwd θ₀ = r_val := by dsimp only [r_bwd, x_bwd, s_bwd]; rw [hj0]; simpa [r_full] using hr
    rw [hφ0, hr0]
  have hmatch := ode_unique_Icc_right isOpen_univ (chart.hV_smooth.of_le (by simp)).contDiffOn (by linarith : -t ≤ 0)
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun τ hτ => hΦ_ode _ hx_in τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    hη_ode hinit (-t) ⟨le_rfl, by linarith⟩
  have hθ_end_le : θ_t (-t) ≤ θ₀ - w_min * t := by
    have := hθt_le (-t) (by linarith); linarith
  refine ⟨θ_t (-t), hθ_end_le, ?_⟩
  have hθ_le2 : θ_t (-t) ≤ 2 * Real.pi := by linarith [hθ_end_le, hθ₀.2, mul_nonneg hw_min_pos.le ht]
  let k : ℕ := j_of (θ_t (-t))
  set θ_rem : ℝ := θ_t (-t) + 2 * Real.pi * (k : ℝ)
  have hθ_rem_mem : θ_rem ∈ Icc (0 : ℝ) (2 * Real.pi) := hrem_bds (θ_t (-t)) hθ_le2
  refine ⟨hθ_rem_mem, hstep_mem k, ?_⟩
  rw [hmatch]
  have hθ_split' : θ_t (-t) = θ_rem + 2 * Real.pi * (((-(k : ℤ)) : ℤ) : ℝ) := by
    push_cast; dsimp only [θ_rem]; ring
  have hsm := hs_bwd_mem (θ_t (-t)) hθ_le2
  set xend := x_bwd (θ_t (-t))
  set send := s_bwd (θ_t (-t))
  have hΔ_per : D.Δφ (θ_t (-t)) xend send = D.Δφ θ_rem xend send ∧
      D.Δs (θ_t (-t)) xend send = D.Δs θ_rem xend send := by
    constructor
    · rw [show D.Δφ (θ_t (-t)) xend send = D.Δφ (θ_rem + 2 * Real.pi * (((-(k : ℤ)) : ℤ) : ℝ)) xend send by rw [← hθ_split']]
      exact periodic_int_add_two_pi (f := fun a => D.Δφ a xend send) (fun a => (D.hΔ_per a xend send hsm).1) θ_rem (-(k : ℤ))
    · rw [show D.Δs (θ_t (-t)) xend send = D.Δs (θ_rem + 2 * Real.pi * (((-(k : ℤ)) : ℤ) : ℝ)) xend send by rw [← hθ_split']]
      exact periodic_int_add_two_pi (f := fun a => D.Δs a xend send) (fun a => (D.hΔ_per a xend send hsm).2.2.1) θ_rem (-(k : ℤ))
  have hφk : φ_bwd (θ_t (-t)) = D.φ_full θ_rem (stepB^[k] (u, s)).1 (stepB^[k] (u, s)).2 := by
    dsimp only [φ_bwd]; rw [hΔ_per.1]; rfl
  have hrk : r_bwd (θ_t (-t)) = D.r_full θ_rem (stepB^[k] (u, s)).1 (stepB^[k] (u, s)).2 := by
    dsimp only [r_bwd]; rw [hΔ_per.2]; rfl
  conv_lhs => rw [hφk, hrk, hθ_split']
  simpa using chart.hΨ_per_int θ_rem _ _ (-(k : ℤ)) 0

/-- Helper: `fderiv ℝ (Φ.flow τ) p v ∈ ambientTangent M (D.collarTorus.param v_τ)` for any `τ : ℝ`
and `v ∈ ambientTangent M p`, whenever `Φ.flow τ (Ψ θ₀ φ₀ (r₀ + ε)) ∈ M` for all small `ε`. -/
private lemma flow_deriv_mem_ambient
    {Φ : LocalFlowAlong chart.V M D.collarTorus.carrier}
    {τ : ℝ} {v₀ v_τ : Euc 2} (hv_τ : Φ.flow τ (D.collarTorus.param v₀) = D.collarTorus.param v_τ)
    {θ₀ φ₀ : ℝ} (hp_eq : chart.Ψ θ₀ φ₀ (D.collarGraphR (θ₀, φ₀)) = D.collarTorus.param v₀)
    {v : Euc n}
    (hDΦ_tang : ∀ w ∈ D.collarTorus.tangentAt v₀,
      fderiv ℝ (Φ.flow τ) (D.collarTorus.param v₀) w ∈ D.collarTorus.tangentAt v_τ)
    (hdecomp : v - (fderiv ℝ D.ρ_rad (D.collarTorus.param v₀) v) •
      deriv (fun r => chart.Ψ θ₀ φ₀ r) (D.collarGraphR (θ₀, φ₀)) ∈ D.collarTorus.tangentAt v₀)
    (hd_Φr : HasDerivAt (fun ε => Φ.flow τ (chart.Ψ θ₀ φ₀ (D.collarGraphR (θ₀, φ₀) + ε)))
      (fderiv ℝ (Φ.flow τ) (D.collarTorus.param v₀)
        (deriv (fun r => chart.Ψ θ₀ φ₀ r) (D.collarGraphR (θ₀, φ₀)))) 0)
    (hev_M : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ.flow τ (chart.Ψ θ₀ φ₀ (D.collarGraphR (θ₀, φ₀) + ε)) ∈ M) :
    fderiv ℝ (Φ.flow τ) (D.collarTorus.param v₀) v ∈ ambientTangent M (D.collarTorus.param v_τ) := by
  rcases chart.hM_sphere with hM_univ | hM_sph
  · unfold ambientTangent; simp [hM_univ]
  · by_cases hM_u : M = Set.univ
    · unfold ambientTangent; simp [hM_u]
    · unfold ambientTangent; rw [ite_eq_right_iff.mpr fun h => (hM_u h).elim]
      set p := D.collarTorus.param v₀
      set p_τ := D.collarTorus.param v_τ
      set n_vec := deriv (fun r => chart.Ψ θ₀ φ₀ r) (D.collarGraphR (θ₀, φ₀))
      -- Any curve γ with γ 0 = p_τ, γ ε ∈ M near 0, HasDerivAt γ ξ 0 satisfies ξ ∈ (span {p_τ})ᗮ
      have horth_of_curve : ∀ (γ : ℝ → Euc n) (ξ : Euc n),
          γ 0 = p_τ → (∀ᶠ ε in 𝓝 (0 : ℝ), γ ε ∈ M) → HasDerivAt γ ξ 0 →
          ξ ∈ (Submodule.span ℝ ({p_τ} : Set (Euc n)))ᗮ := by
        intro γ ξ hγ0 hγM hγd
        have hsq_d : HasDerivAt (fun ε => inner ℝ (γ ε) (γ ε)) (inner ℝ (γ 0) ξ + inner ℝ ξ (γ 0)) 0 :=
          hγd.inner ℝ hγd
        have hsq_ev : (fun ε => inner ℝ (γ ε) (γ ε)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
          filter_upwards [hγM] with ε hε
          rw [real_inner_self_eq_norm_sq, hM_sph _ hε, one_pow]
        have h0 := (hsq_d.congr_of_eventuallyEq hsq_ev.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
        rw [hγ0, real_inner_comm ξ p_τ] at h0
        have hip : inner ℝ p_τ ξ = 0 := by rw [real_inner_comm]; linarith
        intro u hu
        rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
        rw [inner_smul_left, RCLike.conj_to_real, hip, mul_zero]
      -- (1) Tangential part w = v - c • n_vec maps into tangentAt v_τ ⊆ (span {p_τ})ᗮ
      have hw_orth : fderiv ℝ (Φ.flow τ) p (v - (fderiv ℝ D.ρ_rad p v) • n_vec) ∈
          (Submodule.span ℝ ({p_τ} : Set (Euc n)))ᗮ := by
        rcases hDΦ_tang _ hdecomp with ⟨u, hu⟩
        rw [← hu]
        have hl : HasDerivAt (fun s : ℝ => v_τ + s • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v_τ
        have hT_at : HasFDerivAt D.collarTorus.param (fderiv ℝ D.collarTorus.param v_τ) (v_τ + (0 : ℝ) • u) := by
          simpa using (D.collarTorus.smooth.differentiable (by simp) v_τ).hasFDerivAt
        have hd_T : HasDerivAt (fun s : ℝ => D.collarTorus.param (v_τ + s • u))
            (fderiv ℝ D.collarTorus.param v_τ u) 0 := by
          simpa [Function.comp_def] using hT_at.comp_hasDerivAt 0 hl
        exact horth_of_curve (fun s : ℝ => D.collarTorus.param (v_τ + s • u)) _ (by simp [p_τ])
          (Filter.Eventually.of_forall fun s => D.collarTorus.subset_ambient _) hd_T
      -- (2) Normal part n_vec maps into (span {p_τ})ᗮ via hev_M
      have hn_orth : fderiv ℝ (Φ.flow τ) p n_vec ∈ (Submodule.span ℝ ({p_τ} : Set (Euc n)))ᗮ :=
        horth_of_curve (fun ε => Φ.flow τ (chart.Ψ θ₀ φ₀ (D.collarGraphR (θ₀, φ₀) + ε))) _
          (by rw [add_zero, hp_eq, hv_τ]) hev_M hd_Φr
      have hv_rew : v = (v - (fderiv ℝ D.ρ_rad p v) • n_vec) + (fderiv ℝ D.ρ_rad p v) • n_vec := by abel
      rw [hv_rew, map_add, map_smul]
      exact Submodule.add_mem _ hw_orth (Submodule.smul_mem _ _ hn_orth)

/-- **Main Forward Normal Hyperbolicity Theorem (System 1 attracting band & System 2):**
From forward strip contraction `|S_ret u s - h (X_ret u s)| ≤ q * |s - h u|` (`0 < q < 1`),
`D.collarTorus` is absolutely `j`-normally attracting for `chart.V` for ALL `j ≥ 1`. -/
theorem collarTorus_isAbsJNormallyAttracting_all_of_fwd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hret_in : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂)
    (hcontr : ∀ u s, s ∈ Icc D.s₁ D.s₂ →
      |D.S_ret u s - D.h (D.X_ret u s)| ≤ q * |s - D.h u|) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting chart.V D.collarTorus j := by
  obtain ⟨Φ, _, _⟩ := localFlowAlong_of_isInvariantSet chart.hV_smooth
    D.collarTorus.isCompact_carrier D.collarTorus_isInvariantSet
  obtain ⟨M_n, M_ℓ, hMn, hMℓ, hρ_equiv⟩ := D.ρ_rad_quotNorm_equiv
  obtain ⟨C_init, C_end, hCinit, hCend, hEnd_bd, hLift⟩ := D.exists_normal_lift_and_readout_bounds
  obtain ⟨w_min, w_max, hw_min_pos, hw_bd⟩ := D.collar_speed_strip_bounds
  set nu : ℝ := (-Real.log q) * w_min / (2 * Real.pi)
  have hlogq : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hnu_pos : 0 < nu := by positivity
  set C_n : ℝ := M_n * (C_end * C_init * q⁻¹) * M_ℓ
  have hCn_pos : 0 < C_n := by positivity
  refine isAbsJNormallyAttracting_all_of_diophantine_and_return (by simp) chart.hV_smooth
    D.collarTorus D.collarTorus_smoothlyConjToDiophantineFlow Φ hCn_pos hnu_pos ?_
  intro t ht v₀ v hv
  set p := D.collarTorus.param v₀
  set θ₀_raw := 2 * Real.pi * v₀.ofLp 0
  set φ₀ := 2 * Real.pi * v₀.ofLp 1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k0 : ℤ := ⌊θ₀_raw / (2 * Real.pi)⌋
  set θ₀ : ℝ := θ₀_raw - 2 * Real.pi * (k0 : ℝ)
  have hθ₀_ico : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₀_raw / (2 * Real.pi))); dsimp only [θ₀]; linarith,
     by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₀_raw / (2 * Real.pi))); dsimp only [θ₀]; linarith⟩
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self hθ₀_ico
  have hΨ_eq_shift : ∀ r, chart.Ψ θ₀_raw φ₀ r = chart.Ψ θ₀ φ₀ r := fun r => by
    rw [show θ₀_raw = θ₀ + 2 * Real.pi * (k0 : ℝ) by dsimp only [θ₀]; ring]
    simpa using chart.hΨ_per_int θ₀ φ₀ r k0 0
  have hR_eq_shift : D.collarGraphR (θ₀_raw, φ₀) = D.collarGraphR (θ₀, φ₀) := by
    rw [show θ₀_raw = θ₀ + 2 * Real.pi * (k0 : ℝ) by dsimp only [θ₀]; ring]
    simpa using periodic_int_prod_add_two_pi D.collarGraphR_periodic θ₀ φ₀ k0 0
  set r₀ := D.collarGraphR (θ₀, φ₀)
  have hbd0 := D.collarGraphR_bounds θ₀ φ₀
  set n_vec := deriv (fun r => chart.Ψ θ₀ φ₀ r) r₀
  have hn_vec_eq : deriv (fun r => chart.Ψ θ₀_raw φ₀ r) (D.collarGraphR (θ₀_raw, φ₀)) = n_vec := by
    rw [hR_eq_shift]; congr 1; funext r; exact hΨ_eq_shift r
  have hp_eq : chart.Ψ θ₀ φ₀ r₀ = p := by
    rw [← hΨ_eq_shift, ← hR_eq_shift]
    exact (chart.hmkTorus_param _ _ _ _ v₀).symm
  rcases Φ.mem_inv t p ⟨v₀, rfl⟩ with ⟨v_t, hv_t⟩
  have ⟨hvan_0, _, hdecomp_0, _, hle_0⟩ := hρ_equiv v₀
  have ⟨hvan_t, _, _, hqu_t, _⟩ := hρ_equiv v_t
  have hts_eq : D.collarTorus.tangentSpace (Φ.flow t p) = D.collarTorus.tangentAt v_t := by
    rw [← hv_t]; exact D.collarTorus.tangentSpace_param v_t
  rw [hts_eq]
  obtain ⟨u_c, s_c, hu0, hs0, hev⟩ := hLift θ₀ hθ₀_mem φ₀
  obtain ⟨U_f, hUf_open, hKUf, hΦ0_f, hΦ_ode_f, hΦ_diff⟩ := Φ.local_ode (t + 1) (by linarith)
  have hΦ_at : DifferentiableAt ℝ (Φ.flow t) p :=
    (hΦ_diff t ⟨by linarith, by linarith⟩ p (hKUf ⟨v₀, rfl⟩)).differentiableAt (hUf_open.mem_nhds (hKUf ⟨v₀, rfl⟩))
  have hDΦ_tang : ∀ w ∈ D.collarTorus.tangentAt v₀, fderiv ℝ (Φ.flow t) p w ∈ D.collarTorus.tangentAt v_t := by
    rintro w ⟨u, rfl⟩
    let γ : ℝ → Euc n := fun s => Φ.flow t (D.collarTorus.param (v₀ + s • u))
    have hγ0 : γ 0 = D.collarTorus.param v_t := by simp [γ, p, hv_t]
    have hγ_mem : ∀ s, γ s ∈ D.collarTorus.carrier := fun s => Φ.mem_inv t _ ⟨v₀ + s • u, rfl⟩
    have hl : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
    have hT_at : HasFDerivAt D.collarTorus.param (fderiv ℝ D.collarTorus.param v₀) (v₀ + (0 : ℝ) • u) := by
      simpa using (D.collarTorus.smooth.differentiable (by simp) v₀).hasFDerivAt
    have hd_T : HasDerivAt (fun s : ℝ => D.collarTorus.param (v₀ + s • u)) (fderiv ℝ D.collarTorus.param v₀ u) 0 := by
      simpa [Function.comp_def] using hT_at.comp_hasDerivAt 0 hl
    have hΦ_at' : HasFDerivAt (Φ.flow t) (fderiv ℝ (Φ.flow t) p) (D.collarTorus.param (v₀ + (0 : ℝ) • u)) := by
      simpa [p] using hΦ_at.hasFDerivAt
    have hd_γ : HasDerivAt γ (fderiv ℝ (Φ.flow t) p (fderiv ℝ D.collarTorus.param v₀ u)) 0 := by
      simpa [Function.comp_def, γ] using hΦ_at'.comp_hasDerivAt 0 hd_T
    exact deriv_mem_tangentAt_of_mem_carrier (by simp) D.collarTorus hγ0 hγ_mem hd_γ
  have hw_mem : v - (fderiv ℝ D.ρ_rad p v) • n_vec ∈ D.collarTorus.tangentAt v₀ := by
    rw [← hn_vec_eq]; exact hdecomp_0 v hv
  have hd_r : HasDerivAt (fun ε : ℝ => chart.Ψ θ₀ φ₀ (r₀ + ε)) n_vec 0 := by
    have hopen3 : IsOpen {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ₀, φ₀, r₀) ⟨hbd0.2.2.1, hbd0.2.2.2⟩).differentiableAt
      (hopen3.mem_nhds ⟨hbd0.2.2.1, hbd0.2.2.2⟩)
    have hl3 : HasDerivAt (fun ε : ℝ => r₀ + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add r₀
    have hl : HasDerivAt (fun ε : ℝ => (θ₀, φ₀, r₀ + ε)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) θ₀).prodMk ((hasDerivAt_const (0 : ℝ) φ₀).prodMk hl3)
    have hΨ_at : HasFDerivAt (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2)
        (fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (θ₀, φ₀, r₀)) (θ₀, φ₀, r₀ + 0) := by
      simpa using hΨ_diff.hasFDerivAt
    have hn_eq : fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (θ₀, φ₀, r₀) (0, 0, 1) = n_vec := by
      have hl' : HasDerivAt (fun r : ℝ => (θ₀, φ₀, r)) (0, 0, 1) r₀ :=
        (hasDerivAt_const r₀ θ₀).prodMk ((hasDerivAt_const r₀ φ₀).prodMk (hasDerivAt_id r₀))
      exact (hΨ_diff.hasFDerivAt.comp_hasDerivAt r₀ hl').deriv.symm
    have hc := hΨ_at.comp_hasDerivAt 0 hl
    rw [hn_eq] at hc; simpa [Function.comp_def] using hc
  have hd_Φr : HasDerivAt (fun ε => Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + ε))) (fderiv ℝ (Φ.flow t) p n_vec) 0 := by
    have hΦ_at' : HasFDerivAt (Φ.flow t) (fderiv ℝ (Φ.flow t) p) (chart.Ψ θ₀ φ₀ (r₀ + 0)) := by
      simpa [hp_eq] using hΦ_at.hasFDerivAt
    simpa [Function.comp_def] using hΦ_at'.comp_hasDerivAt 0 hd_r
  have hev_U : ∀ᶠ ε in 𝓝 (0 : ℝ), chart.Ψ θ₀ φ₀ (r₀ + ε) ∈ U_f :=
    hd_r.continuousAt.eventually (hUf_open.mem_nhds (by dsimp only; rw [add_zero, hp_eq]; exact hKUf ⟨v₀, rfl⟩))
  have hev_M : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + ε)) ∈ M := by
    filter_upwards [hev, hev_U] with ε ⟨hφ_ε, hr_ε, hs_ε, _⟩ hU_ε
    obtain ⟨θ_end, _, hrem_m, hsk_m, hmatch⟩ :=
      D.exists_collar_flow_match_fwd hw_min_pos hw_bd hret_in ht hΦ0_f hΦ_ode_f hθ₀_ico hs_ε hφ_ε hr_ε hU_ε
    rw [hmatch]
    have hrem_le : |θ_end - 2 * Real.pi * (Nat.floor (θ_end / (2 * Real.pi)) : ℝ)| ≤ 3 * Real.pi :=
      abs_le.mpr ⟨by linarith [hrem_m.1, Real.pi_pos], by linarith [hrem_m.2, Real.pi_pos]⟩
    exact chart.hΨ_mem _ _ _ (D.r_full_bounds hrem_le hsk_m).2.2.1 (D.r_full_bounds hrem_le hsk_m).2.2.2
  have hDΦ_amb : fderiv ℝ (Φ.flow t) p v ∈ ambientTangent M (D.collarTorus.param v_t) :=
    D.flow_deriv_mem_ambient hv_t.symm hp_eq hDΦ_tang hw_mem hd_Φr hev_M
  have hℓ_split : fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p v) =
      fderiv ℝ D.ρ_rad p v * fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p n_vec) := by
    have hv_rew : v = (v - (fderiv ℝ D.ρ_rad p v) • n_vec) + (fderiv ℝ D.ρ_rad p v) • n_vec := by abel
    conv_lhs => rw [hv_rew, map_add, map_smul, map_add, map_smul,
      hvan_t _ (hDΦ_tang _ hw_mem), zero_add, smul_eq_mul]
  have hnormal_deriv_bd : |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p n_vec)| ≤
      (C_end * C_init * q⁻¹) * Real.exp (-nu * t) := by
    have hpt_U : D.collarTorus.param v_t ∈ chart.U_amb := by
      rw [collarTorus, chart.hmkTorus_param]
      have hbd := D.collarGraphR_bounds (2 * Real.pi * v_t.ofLp 0) (2 * Real.pi * v_t.ofLp 1)
      exact chart.hΨ_in_U _ _ _ hbd.2.2.1 hbd.2.2.2
    have hρ_at : HasFDerivAt D.ρ_rad (fderiv ℝ D.ρ_rad (D.collarTorus.param v_t))
        (Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + 0))) := by
      rw [add_zero, hp_eq, ← hv_t]
      exact ((D.ρ_rad_smooth.differentiableOn (by simp) _ hpt_U).differentiableAt
        (chart.hU_open.mem_nhds hpt_U)).hasFDerivAt
    have hd_all : HasDerivAt (fun ε => D.ρ_rad (Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + ε))))
        (fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p n_vec)) 0 := by
      simpa [Function.comp_def] using hρ_at.comp_hasDerivAt 0 hd_Φr
    have hslope : Tendsto (fun m : ℕ => ((m : ℝ) + 1) *
        |D.ρ_rad (Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + ((m : ℝ) + 1)⁻¹)))|) atTop
        (nhds |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p n_vec)|) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hd_all).norm
      have ht_seq : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Filter.Eventually.of_forall fun m => inv_ne_zero (by positivity))
      have h0 : D.ρ_rad (Φ.flow t (chart.Ψ θ₀ φ₀ (r₀ + 0))) = 0 := by
        rw [add_zero, hp_eq, ← hv_t]; exact D.ρ_rad_zero_on_torus v_t
      have hcomp := h1.comp ht_seq
      refine hcomp.congr fun m => ?_
      simp only [Function.comp_def, slope_def_field, sub_zero, h0, div_inv_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      ring
    refine le_of_tendsto hslope ?_
    have hseq0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hev_m := hseq0.eventually (hev.and hev_U)
    filter_upwards [hev_m] with m ⟨⟨hφ_m, hr_m, hs_m, hdist_m⟩, hU_m⟩
    set ε := ((m : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    obtain ⟨θ_end, hfwd_ge, hθ_rem_mem, hk_mem, hmatch⟩ :=
      D.exists_collar_flow_match_fwd hw_min_pos hw_bd hret_in ht hΦ0_f hΦ_ode_f hθ₀_ico hs_m hφ_m hr_m hU_m
    rw [hmatch]
    have hθ_ge : w_min * t ≤ θ_end := by linarith [hfwd_ge, hθ₀_mem.1]
    let k : ℕ := Nat.floor (θ_end / (2 * Real.pi))
    set θ_rem : ℝ := θ_end - 2 * Real.pi * (k : ℝ)
    let step : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_ret q.1 q.2, D.S_ret q.1 q.2)
    have hiter_dist : ∀ j : ℕ, (step^[j] (u_c ε, s_c ε)).2 ∈ Icc D.s₁ D.s₂ ∧
        |(step^[j] (u_c ε, s_c ε)).2 - D.h (step^[j] (u_c ε, s_c ε)).1| ≤
          q ^ j * |s_c ε - D.h (u_c ε)| := by
      intro j
      induction j with
      | zero => exact ⟨hs_m, by simp⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hret_in _ _ ih.1, ?_⟩
        calc |D.S_ret _ _ - D.h (D.X_ret _ _)|
            ≤ q * |(step^[j] (u_c ε, s_c ε)).2 - D.h (step^[j] (u_c ε, s_c ε)).1| := hcontr _ _ ih.1
          _ ≤ q * (q ^ j * |s_c ε - D.h (u_c ε)|) := mul_le_mul_of_nonneg_left ih.2 hq0.le
          _ = q ^ (j + 1) * |s_c ε - D.h (u_c ε)| := by rw [pow_succ']; ring
    set uk := (step^[k] (u_c ε, s_c ε)).1
    set sk := (step^[k] (u_c ε, s_c ε)).2
    have hk_dist : |sk - D.h uk| ≤ q ^ k * |s_c ε - D.h (u_c ε)| := (hiter_dist k).2
    have hEnd := hEnd_bd θ_rem hθ_rem_mem uk sk hk_mem
    have hqk_le : q ^ k ≤ q⁻¹ * Real.exp (-nu * t) := by
      have hk_gt : w_min * t / (2 * Real.pi) - 1 < (k : ℝ) := by
        have h1 : w_min * t / (2 * Real.pi) ≤ θ_end / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hθ_ge h2pi_pos.le
        have h2 := Nat.lt_floor_add_one (θ_end / (2 * Real.pi))
        linarith
      have hpow_exp : q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
      have hqinv_exp : q⁻¹ * Real.exp (-nu * t) = Real.exp ((w_min * t / (2 * Real.pi) - 1) * Real.log q) := by
        conv_lhs => rw [← Real.exp_log hq0]
        rw [← Real.exp_neg, ← Real.exp_add]
        congr 1; dsimp only [nu]; ring
      rw [hpow_exp, hqinv_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk_gt.le (Real.log_neg hq0 hq1).le)
    rw [abs_of_pos hε_pos] at hdist_m
    calc ((m : ℝ) + 1) * |D.ρ_rad (chart.Ψ θ_rem (D.φ_full θ_rem uk sk) (D.r_full θ_rem uk sk))|
        ≤ ((m : ℝ) + 1) * (C_end * |sk - D.h uk|) := mul_le_mul_of_nonneg_left hEnd (by positivity)
      _ ≤ ((m : ℝ) + 1) * (C_end * (q ^ k * |s_c ε - D.h (u_c ε)|)) := by gcongr
      _ ≤ ((m : ℝ) + 1) * (C_end * (q ^ k * (C_init * ε))) := by gcongr
      _ = C_end * C_init * q ^ k := by dsimp only [ε]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ C_end * C_init * (q⁻¹ * Real.exp (-nu * t)) := by gcongr
      _ = C_end * C_init * q⁻¹ * Real.exp (-nu * t) := by ring
  calc quotNorm (D.collarTorus.tangentAt v_t) (fderiv ℝ (Φ.flow t) p v)
      ≤ M_n * |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p v)| := hqu_t _ hDΦ_amb
    _ = M_n * (|fderiv ℝ D.ρ_rad p v| * |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow t) p n_vec)|) := by
        rw [hℓ_split, abs_mul]
    _ ≤ M_n * ((M_ℓ * quotNorm (D.collarTorus.tangentAt v₀) v) * ((C_end * C_init * q⁻¹) * Real.exp (-nu * t))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hle_0 v) hnormal_deriv_bd (abs_nonneg _) (mul_nonneg hMℓ.le (quotNorm_nonneg _ _)))
          hMn.le
    _ = C_n * Real.exp (-nu * t) * quotNorm (D.collarTorus.tangentAt v₀) v := by
        dsimp only [C_n]; ring

/-- **Main Backward Normal Hyperbolicity Theorem (System 1 repelling band):**
From backward strip contraction `|S_bwd u s - h (X_bwd u s)| ≤ q * |s - h u|` (`0 < q < 1`),
`D.collarTorus` is absolutely `j`-normally attracting for `-chart.V` (i.e. normally repelling
for `chart.V`) for ALL `j ≥ 1`. -/
theorem collarTorus_isAbsJNormallyAttracting_neg_all_of_bwd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hret_bwd_in : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂)
    (hcontr_bwd : ∀ u s, s ∈ Icc D.s₁ D.s₂ →
      |D.S_bwd u s - D.h (D.X_bwd u s)| ≤ q * |s - D.h u|) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (fun x => -chart.V x) D.collarTorus j := by
  obtain ⟨Φ, _, _⟩ := localFlowAlong_of_isInvariantSet chart.hV_smooth
    D.collarTorus.isCompact_carrier D.collarTorus_isInvariantSet
  obtain ⟨M_n, M_ℓ, hMn, hMℓ, hρ_equiv⟩ := D.ρ_rad_quotNorm_equiv
  obtain ⟨C_init, C_end, hCinit, hCend, hEnd_bd, hLift⟩ := D.exists_normal_lift_and_readout_bounds
  obtain ⟨w_min, w_max, hw_min_pos, hw_bd⟩ := D.collar_speed_strip_bounds
  set nu : ℝ := (-Real.log q) * w_min / (2 * Real.pi)
  have hlogq : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hnu_pos : 0 < nu := by positivity
  set C_n : ℝ := M_n * (C_end * C_init * q⁻¹ * q⁻¹) * M_ℓ
  have hCn_pos : 0 < C_n := by positivity
  refine isAbsJNormallyAttracting_neg_of_backward_contraction (by simp) chart.hV_smooth
    D.collarTorus D.collarTorus_smoothlyConjToDiophantineFlow Φ hCn_pos hnu_pos ?_
  intro t ht v₀ v hv
  set p := D.collarTorus.param v₀
  set θ₀_raw := 2 * Real.pi * v₀.ofLp 0
  set φ₀ := 2 * Real.pi * v₀.ofLp 1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let k0 : ℤ := ⌊θ₀_raw / (2 * Real.pi)⌋
  set θ₀ : ℝ := θ₀_raw - 2 * Real.pi * (k0 : ℝ)
  have hθ₀_ico : θ₀ ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨by have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (θ₀_raw / (2 * Real.pi))); dsimp only [θ₀]; linarith,
     by have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (θ₀_raw / (2 * Real.pi))); dsimp only [θ₀]; linarith⟩
  have hθ₀_mem : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self hθ₀_ico
  have hΨ_eq_shift : ∀ r, chart.Ψ θ₀_raw φ₀ r = chart.Ψ θ₀ φ₀ r := fun r => by
    rw [show θ₀_raw = θ₀ + 2 * Real.pi * (k0 : ℝ) by dsimp only [θ₀]; ring]
    simpa using chart.hΨ_per_int θ₀ φ₀ r k0 0
  have hR_eq_shift : D.collarGraphR (θ₀_raw, φ₀) = D.collarGraphR (θ₀, φ₀) := by
    rw [show θ₀_raw = θ₀ + 2 * Real.pi * (k0 : ℝ) by dsimp only [θ₀]; ring]
    simpa using periodic_int_prod_add_two_pi D.collarGraphR_periodic θ₀ φ₀ k0 0
  set r₀ := D.collarGraphR (θ₀, φ₀)
  have hbd0 := D.collarGraphR_bounds θ₀ φ₀
  set n_vec := deriv (fun r => chart.Ψ θ₀ φ₀ r) r₀
  have hn_vec_eq : deriv (fun r => chart.Ψ θ₀_raw φ₀ r) (D.collarGraphR (θ₀_raw, φ₀)) = n_vec := by
    rw [hR_eq_shift]; congr 1; funext r; exact hΨ_eq_shift r
  have hp_eq : chart.Ψ θ₀ φ₀ r₀ = p := by
    rw [← hΨ_eq_shift, ← hR_eq_shift]
    exact (chart.hmkTorus_param _ _ _ _ v₀).symm
  rcases Φ.mem_inv (-t) p ⟨v₀, rfl⟩ with ⟨v_t, hv_t⟩
  have ⟨hvan_0, _, hdecomp_0, _, hle_0⟩ := hρ_equiv v₀
  have ⟨hvan_t, _, _, hqu_t, _⟩ := hρ_equiv v_t
  have hts_eq : D.collarTorus.tangentSpace (Φ.flow (-t) p) = D.collarTorus.tangentAt v_t := by
    rw [← hv_t]; exact D.collarTorus.tangentSpace_param v_t
  rw [hts_eq]
  obtain ⟨u_c, s_c, hu0, hs0, hev⟩ := hLift θ₀ hθ₀_mem φ₀
  obtain ⟨U_f, hUf_open, hKUf, hΦ0_f, hΦ_ode_f, hΦ_diff⟩ := Φ.local_ode (t + 1) (by linarith)
  have hΦ_at : DifferentiableAt ℝ (Φ.flow (-t)) p :=
    (hΦ_diff (-t) ⟨by linarith, by linarith⟩ p (hKUf ⟨v₀, rfl⟩)).differentiableAt (hUf_open.mem_nhds (hKUf ⟨v₀, rfl⟩))
  have hDΦ_tang : ∀ w ∈ D.collarTorus.tangentAt v₀, fderiv ℝ (Φ.flow (-t)) p w ∈ D.collarTorus.tangentAt v_t := by
    rintro w ⟨u, rfl⟩
    let γ : ℝ → Euc n := fun s => Φ.flow (-t) (D.collarTorus.param (v₀ + s • u))
    have hγ0 : γ 0 = D.collarTorus.param v_t := by simp [γ, p, hv_t]
    have hγ_mem : ∀ s, γ s ∈ D.collarTorus.carrier := fun s => Φ.mem_inv (-t) _ ⟨v₀ + s • u, rfl⟩
    have hl : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
    have hT_at : HasFDerivAt D.collarTorus.param (fderiv ℝ D.collarTorus.param v₀) (v₀ + (0 : ℝ) • u) := by
      simpa using (D.collarTorus.smooth.differentiable (by simp) v₀).hasFDerivAt
    have hd_T : HasDerivAt (fun s : ℝ => D.collarTorus.param (v₀ + s • u)) (fderiv ℝ D.collarTorus.param v₀ u) 0 := by
      simpa [Function.comp_def] using hT_at.comp_hasDerivAt 0 hl
    have hΦ_at' : HasFDerivAt (Φ.flow (-t)) (fderiv ℝ (Φ.flow (-t)) p) (D.collarTorus.param (v₀ + (0 : ℝ) • u)) := by
      simpa [p] using hΦ_at.hasFDerivAt
    have hd_γ : HasDerivAt γ (fderiv ℝ (Φ.flow (-t)) p (fderiv ℝ D.collarTorus.param v₀ u)) 0 := by
      simpa [Function.comp_def, γ] using hΦ_at'.comp_hasDerivAt 0 hd_T
    exact deriv_mem_tangentAt_of_mem_carrier (by simp) D.collarTorus hγ0 hγ_mem hd_γ
  have hw_mem : v - (fderiv ℝ D.ρ_rad p v) • n_vec ∈ D.collarTorus.tangentAt v₀ := by
    rw [← hn_vec_eq]; exact hdecomp_0 v hv
  have hd_r : HasDerivAt (fun ε : ℝ => chart.Ψ θ₀ φ₀ (r₀ + ε)) n_vec 0 := by
    have hopen3 : IsOpen {x : ℝ × ℝ × ℝ | 0 < x.2.2 ∧ x.2.2 < 1 / 4} :=
      (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
        (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)
    have hΨ_diff := (chart.hΨ_smooth.differentiableOn (by simp) (θ₀, φ₀, r₀) ⟨hbd0.2.2.1, hbd0.2.2.2⟩).differentiableAt
      (hopen3.mem_nhds ⟨hbd0.2.2.1, hbd0.2.2.2⟩)
    have hl3 : HasDerivAt (fun ε : ℝ => r₀ + ε) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add r₀
    have hl : HasDerivAt (fun ε : ℝ => (θ₀, φ₀, r₀ + ε)) (0, 0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) θ₀).prodMk ((hasDerivAt_const (0 : ℝ) φ₀).prodMk hl3)
    have hΨ_at : HasFDerivAt (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2)
        (fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (θ₀, φ₀, r₀)) (θ₀, φ₀, r₀ + 0) := by
      simpa using hΨ_diff.hasFDerivAt
    have hn_eq : fderiv ℝ (fun x : ℝ × ℝ × ℝ => chart.Ψ x.1 x.2.1 x.2.2) (θ₀, φ₀, r₀) (0, 0, 1) = n_vec := by
      have hl' : HasDerivAt (fun r : ℝ => (θ₀, φ₀, r)) (0, 0, 1) r₀ :=
        (hasDerivAt_const r₀ θ₀).prodMk ((hasDerivAt_const r₀ φ₀).prodMk (hasDerivAt_id r₀))
      exact (hΨ_diff.hasFDerivAt.comp_hasDerivAt r₀ hl').deriv.symm
    have hc := hΨ_at.comp_hasDerivAt 0 hl
    rw [hn_eq] at hc; simpa [Function.comp_def] using hc
  have hd_Φr : HasDerivAt (fun ε => Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + ε))) (fderiv ℝ (Φ.flow (-t)) p n_vec) 0 := by
    have hΦ_at' : HasFDerivAt (Φ.flow (-t)) (fderiv ℝ (Φ.flow (-t)) p) (chart.Ψ θ₀ φ₀ (r₀ + 0)) := by
      simpa [hp_eq] using hΦ_at.hasFDerivAt
    simpa [Function.comp_def] using hΦ_at'.comp_hasDerivAt 0 hd_r
  have hev_U : ∀ᶠ ε in 𝓝 (0 : ℝ), chart.Ψ θ₀ φ₀ (r₀ + ε) ∈ U_f :=
    hd_r.continuousAt.eventually (hUf_open.mem_nhds (by dsimp only; rw [add_zero, hp_eq]; exact hKUf ⟨v₀, rfl⟩))
  have hev_M : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + ε)) ∈ M := by
    filter_upwards [hev, hev_U] with ε ⟨hφ_ε, hr_ε, hs_ε, _⟩ hU_ε
    obtain ⟨θ_end, _, hrem_m, hsk_m, hmatch⟩ :=
      D.exists_collar_flow_match_bwd hw_min_pos hw_bd hret_bwd_in ht hΦ0_f hΦ_ode_f hθ₀_ico hs_ε hφ_ε hr_ε hU_ε
    rw [hmatch]
    have hrem_le : |θ_end + 2 * Real.pi * (Int.toNat (-⌊θ_end / (2 * Real.pi)⌋) : ℝ)| ≤ 3 * Real.pi :=
      abs_le.mpr ⟨by linarith [hrem_m.1, Real.pi_pos], by linarith [hrem_m.2, Real.pi_pos]⟩
    exact chart.hΨ_mem _ _ _ (D.r_full_bounds hrem_le hsk_m).2.2.1 (D.r_full_bounds hrem_le hsk_m).2.2.2
  have hDΦ_amb : fderiv ℝ (Φ.flow (-t)) p v ∈ ambientTangent M (D.collarTorus.param v_t) :=
    D.flow_deriv_mem_ambient hv_t.symm hp_eq hDΦ_tang hw_mem hd_Φr hev_M
  have hℓ_split : fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p v) =
      fderiv ℝ D.ρ_rad p v * fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p n_vec) := by
    have hv_rew : v = (v - (fderiv ℝ D.ρ_rad p v) • n_vec) + (fderiv ℝ D.ρ_rad p v) • n_vec := by abel
    conv_lhs => rw [hv_rew, map_add, map_smul, map_add, map_smul,
      hvan_t _ (hDΦ_tang _ hw_mem), zero_add, smul_eq_mul]
  have hnormal_deriv_bd : |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p n_vec)| ≤
      (C_end * C_init * q⁻¹ * q⁻¹) * Real.exp (-nu * t) := by
    have hpt_U : D.collarTorus.param v_t ∈ chart.U_amb := by
      rw [collarTorus, chart.hmkTorus_param]
      have hbd := D.collarGraphR_bounds (2 * Real.pi * v_t.ofLp 0) (2 * Real.pi * v_t.ofLp 1)
      exact chart.hΨ_in_U _ _ _ hbd.2.2.1 hbd.2.2.2
    have hρ_at : HasFDerivAt D.ρ_rad (fderiv ℝ D.ρ_rad (D.collarTorus.param v_t))
        (Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + 0))) := by
      rw [add_zero, hp_eq, ← hv_t]
      exact ((D.ρ_rad_smooth.differentiableOn (by simp) _ hpt_U).differentiableAt
        (chart.hU_open.mem_nhds hpt_U)).hasFDerivAt
    have hd_all : HasDerivAt (fun ε => D.ρ_rad (Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + ε))))
        (fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p n_vec)) 0 := by
      simpa [Function.comp_def] using hρ_at.comp_hasDerivAt 0 hd_Φr
    have hslope : Tendsto (fun m : ℕ => ((m : ℝ) + 1) *
        |D.ρ_rad (Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + ((m : ℝ) + 1)⁻¹)))|) atTop
        (nhds |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p n_vec)|) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.mp hd_all).norm
      have ht_seq : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Filter.Eventually.of_forall fun m => inv_ne_zero (by positivity))
      have h0 : D.ρ_rad (Φ.flow (-t) (chart.Ψ θ₀ φ₀ (r₀ + 0))) = 0 := by
        rw [add_zero, hp_eq, ← hv_t]; exact D.ρ_rad_zero_on_torus v_t
      have hcomp := h1.comp ht_seq
      refine hcomp.congr fun m => ?_
      simp only [Function.comp_def, slope_def_field, sub_zero, h0, div_inv_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
      ring
    refine le_of_tendsto hslope ?_
    have hseq0 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hev_m := hseq0.eventually (hev.and hev_U)
    filter_upwards [hev_m] with m ⟨⟨hφ_m, hr_m, hs_m, hdist_m⟩, hU_m⟩
    set ε := ((m : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := by positivity
    obtain ⟨θ_end, hbwd_le, hθ_rem_mem, hk_mem, hmatch⟩ :=
      D.exists_collar_flow_match_bwd hw_min_pos hw_bd hret_bwd_in ht hΦ0_f hΦ_ode_f hθ₀_ico hs_m hφ_m hr_m hU_m
    rw [hmatch]
    have hθ_le : θ_end ≤ 2 * Real.pi - w_min * t := by linarith [hbwd_le, hθ₀_mem.2]
    let fl : ℤ := ⌊θ_end / (2 * Real.pi)⌋
    let k : ℕ := Int.toNat (-fl)
    set θ_rem : ℝ := θ_end + 2 * Real.pi * (k : ℝ)
    let step : ℝ × ℝ → ℝ × ℝ := fun q => (D.X_bwd q.1 q.2, D.S_bwd q.1 q.2)
    have hiter_dist : ∀ j : ℕ, (step^[j] (u_c ε, s_c ε)).2 ∈ Icc D.s₁ D.s₂ ∧
        |(step^[j] (u_c ε, s_c ε)).2 - D.h (step^[j] (u_c ε, s_c ε)).1| ≤
          q ^ j * |s_c ε - D.h (u_c ε)| := by
      intro j
      induction j with
      | zero => exact ⟨hs_m, by simp⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨hret_bwd_in _ _ ih.1, ?_⟩
        calc |D.S_bwd _ _ - D.h (D.X_bwd _ _)|
            ≤ q * |(step^[j] (u_c ε, s_c ε)).2 - D.h (step^[j] (u_c ε, s_c ε)).1| := hcontr_bwd _ _ ih.1
          _ ≤ q * (q ^ j * |s_c ε - D.h (u_c ε)|) := mul_le_mul_of_nonneg_left ih.2 hq0.le
          _ = q ^ (j + 1) * |s_c ε - D.h (u_c ε)| := by rw [pow_succ']; ring
    set uk := (step^[k] (u_c ε, s_c ε)).1
    set sk := (step^[k] (u_c ε, s_c ε)).2
    have hk_dist : |sk - D.h uk| ≤ q ^ k * |s_c ε - D.h (u_c ε)| := (hiter_dist k).2
    have hEnd := hEnd_bd θ_rem hθ_rem_mem uk sk hk_mem
    have hqk_le : q ^ k ≤ q⁻¹ * q⁻¹ * Real.exp (-nu * t) := by
      have hk_ge : w_min * t / (2 * Real.pi) - 2 ≤ (k : ℝ) := by
        have h1 : θ_end / (2 * Real.pi) ≤ 1 - w_min * t / (2 * Real.pi) := by
          rw [div_le_iff₀ h2pi_pos]
          have : (1 - w_min * t / (2 * Real.pi)) * (2 * Real.pi) = 2 * Real.pi - w_min * t := by
            field_simp [h2pi_pos.ne']
          linarith
        have hfl_lt : (fl : ℝ) ≤ 1 - w_min * t / (2 * Real.pi) := le_trans (Int.floor_le _) h1
        have hk_ge_neg_fl : -(fl : ℝ) ≤ (k : ℝ) := by
          have : -fl ≤ (k : ℤ) := Int.self_le_toNat (-fl)
          exact_mod_cast this
        linarith
      have hpow_exp : q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, mul_comm]
      have hqinv_exp : q⁻¹ * q⁻¹ * Real.exp (-nu * t) =
          Real.exp ((w_min * t / (2 * Real.pi) - 2) * Real.log q) := by
        conv_lhs => rw [← Real.exp_log hq0]
        rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
        congr 1; dsimp only [nu]; ring
      rw [hpow_exp, hqinv_exp]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk_ge (Real.log_neg hq0 hq1).le)
    rw [abs_of_pos hε_pos] at hdist_m
    calc ((m : ℝ) + 1) * |D.ρ_rad (chart.Ψ θ_rem (D.φ_full θ_rem uk sk) (D.r_full θ_rem uk sk))|
        ≤ ((m : ℝ) + 1) * (C_end * |sk - D.h uk|) := mul_le_mul_of_nonneg_left hEnd (by positivity)
      _ ≤ ((m : ℝ) + 1) * (C_end * (q ^ k * |s_c ε - D.h (u_c ε)|)) := by gcongr
      _ ≤ ((m : ℝ) + 1) * (C_end * (q ^ k * (C_init * ε))) := by gcongr
      _ = C_end * C_init * q ^ k := by dsimp only [ε]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ C_end * C_init * (q⁻¹ * q⁻¹ * Real.exp (-nu * t)) := by gcongr
      _ = C_end * C_init * q⁻¹ * q⁻¹ * Real.exp (-nu * t) := by ring
  calc quotNorm (D.collarTorus.tangentAt v_t) (fderiv ℝ (Φ.flow (-t)) p v)
      ≤ M_n * |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p v)| := hqu_t _ hDΦ_amb
    _ = M_n * (|fderiv ℝ D.ρ_rad p v| * |fderiv ℝ D.ρ_rad (D.collarTorus.param v_t) (fderiv ℝ (Φ.flow (-t)) p n_vec)|) := by
        rw [hℓ_split, abs_mul]
    _ ≤ M_n * ((M_ℓ * quotNorm (D.collarTorus.tangentAt v₀) v) * ((C_end * C_init * q⁻¹ * q⁻¹) * Real.exp (-nu * t))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hle_0 v) hnormal_deriv_bd (abs_nonneg _) (mul_nonneg hMℓ.le (quotNorm_nonneg _ _)))
          hMn.le
    _ = C_n * Real.exp (-nu * t) * quotNorm (D.collarTorus.tangentAt v₀) v := by
        dsimp only [C_n]; ring

/-- Corollary: backward strip contraction implies `∀ j ≥ 1, IsAbsJNormallyHyperbolic chart.V D.collarTorus j`. -/
theorem collarTorus_isAbsJNormallyHyperbolic_all_of_bwd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hret_bwd_in : ∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂)
    (hcontr_bwd : ∀ u s, s ∈ Icc D.s₁ D.s₂ →
      |D.S_bwd u s - D.h (D.X_bwd u s)| ≤ q * |s - D.h u|) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyHyperbolic chart.V D.collarTorus j := fun j hj =>
  isAbsJNormallyHyperbolic_of_neg (D.collarTorus_isAbsJNormallyAttracting_neg_all_of_bwd hq0 hq1 hret_bwd_in hcontr_bwd j hj)

end SuspensionData

end AttractingTori.Proofs.CollarSuspension
