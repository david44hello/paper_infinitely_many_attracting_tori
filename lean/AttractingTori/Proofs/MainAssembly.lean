-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.Poly3D
public import AttractingTori.Proofs.HopfPoly
public import AttractingTori.Proofs.SeriesLimits
public import AttractingTori.Proofs.SeriesLimits6a
public import AttractingTori.Proofs.AveragingBridge
public import AttractingTori.Proofs.BandFlow
public import AttractingTori.Proofs.BandAssembly
public import AttractingTori.Proofs.CollarGeometry
public import AttractingTori.Proofs.CollarSuspension
public import AttractingTori.Proofs.SuspensionCore
public import AttractingTori.Proofs.CircleKAM
public import AttractingTori.Proofs.CircleKAM2
public import AttractingTori.Proofs.ODEFlows
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.MainAssembly

open scoped Real ContDiff Topology BigOperators
open Set Metric Filter AttractingTori
open AttractingTori.Proofs.Poly3D
open AttractingTori.Proofs.HopfPoly
open AttractingTori.Proofs.SeriesLimits
open AttractingTori.Proofs.SeriesLimits6a
open AttractingTori.Proofs.AveragingMain
open AttractingTori.Proofs.SystemInstantiations
open AttractingTori.Proofs.AveragingBridge
open AttractingTori.Proofs.BandFlow
open AttractingTori.Proofs.BandAssembly
open AttractingTori.Proofs.CollarGeometry
open AttractingTori.Proofs.CollarSuspension
open AttractingTori.Proofs.SuspensionCore
open AttractingTori.Proofs.CircleKAM
open AttractingTori.Proofs.CircleKAM2
open AttractingTori.Proofs.ODEFlows

/-!
# Final Assembly for Theorem 1.1(a) and Theorem 1.1(c)

Instantiates `BandAssembly.abstract_band_assembly` on all three attracting bands:
1. System 1 (`polyField3D c`) around `s₀ = 13/14` (forward-attracting even tori `T (2k)`),
2. Time-and-angle-reversed System 1 (`polyField3D c`) around `s₀ = 1/14` (repelling odd tori
   `T (2k + 1)`),
3. System 2 (`hopfPolyField c`) around `s₀ = 13/14` (attracting tori on `S³`, plus stereographic
   transfer to a nowhere-vanishing polynomial vector field on `ℝ³`),

and combines them with `CircleKAM2.exists_good_param_pair`, `CollarSuspension`, `CollarGeometry`,
and `SuspensionCore.theorem_1_1_c_R3_of_S3` to prove `theorem_1_1_a_proof` and
`theorem_1_1_c_proof`.
-/

/-! ### 1. Elementary Linear & Derivative Helpers for Reversal -/

private noncomputable def euc3NegX : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ![-p.ofLp 0, p.ofLp 1, p.ofLp 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }
    1 fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_three]

private lemma norm_euc3NegX_le : ‖euc3NegX‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private noncomputable def euc4NegΘX : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ![-p.ofLp 0, -p.ofLp 1, p.ofLp 2, p.ofLp 3]
      map_add' := fun p q => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }
    1 fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp [Fin.sum_univ_four]

private lemma per_sub_two_pi {f : ℝ → ℝ} (h : ∀ x, f (x + 2 * Real.pi) = f x) (x : ℝ) :
    f (x - 2 * Real.pi) = f x := by
  have := h (x - 2 * Real.pi)
  rw [sub_add_cancel] at this
  exact this.symm

private lemma iteratedDeriv_neg_fun (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv k (fun t => -f t) x = -iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t => -f t) = -(iteratedDeriv k f) :=
      funext ih
    rw [hfun, deriv.neg]

private lemma norm_iteratedFDeriv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (f : E → ℝ) (p : E) :
    ‖iteratedFDeriv ℝ k (fun x => -f x) p‖ = ‖iteratedFDeriv ℝ k f p‖ := by
  change ‖iteratedFDeriv ℝ k (-f) p‖ = _
  rw [iteratedFDeriv_neg, Pi.neg_apply, norm_neg]

private lemma tendstoUniformlyOn_neg {ι α : Type*} {F : ι → α → ℝ} {f : α → ℝ}
    {p : Filter ι} {s : Set α} (h : TendstoUniformlyOn F f p s) :
    TendstoUniformlyOn (fun i x => -F i x) (fun x => -f x) p s := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with i hi x hx
  have h1 := hi x hx
  simpa [Real.dist_eq, sub_eq_add_neg, abs_sub_comm] using h1

private lemma two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

private lemma delta_sys_bounds :
    let δ : ℝ := radQ (1 / 168) 8 / 4
    0 < δ ∧ δ < 1 / 100 := by
  dsimp only [radQ]
  constructor <;> norm_num

/-! ### 2. `BandInput` Instantiations for the Three Bands -/

private lemma contDiffOn_F_alt {s₀ c₀ δ : ℝ} (hlo : 0 < s₀ - δ) (hhi : s₀ + δ < 1) :
    ContDiffOn ℝ ∞ (Function.uncurry F_alt)
      (Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ)) := by
  have hsin_ne : ∀ p ∈ Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ),
      4 * Real.sin (Real.pi * p.2) ≠ 0 := by
    intro p hp
    have hs0 : 0 < p.2 := lt_trans hlo hp.2.1
    have hs1 : p.2 < 1 := lt_trans hp.2.2 hhi
    have hsin : 0 < Real.sin (Real.pi * p.2) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
    exact mul_ne_zero (by norm_num) hsin.ne'
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.pi * Real.exp (-2) / (4 * Real.sin (Real.pi * p.2)))
      (Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ)) :=
    contDiffOn_const.div
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))).contDiffOn)
      hsin_ne
  unfold Function.uncurry F_alt
  exact contDiffOn_const.mul (contDiff_fst.contDiffOn.add h1)

private lemma hasDerivAt_F_alt_c (c s : ℝ) :
    HasDerivAt (fun c' => F_alt c' s) (-2 * Real.pi) c := by
  unfold F_alt
  have h := ((hasDerivAt_id c).add_const (Real.pi * Real.exp (-2) / (4 * Real.sin (Real.pi * s)))).const_mul
    (-2 * Real.pi)
  simpa using h

private lemma contDiffOn_F_cot {s₀ c₀ δ : ℝ} (hlo : 0 < s₀ - δ) (hhi : s₀ + δ < 1) :
    ContDiffOn ℝ ∞ (Function.uncurry F_cot)
      (Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ)) := by
  have hsin_ne : ∀ p ∈ Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ),
      Real.sin (Real.pi * p.2) ≠ 0 := by
    intro p hp
    have hs0 : 0 < p.2 := lt_trans hlo hp.2.1
    have hs1 : p.2 < 1 := lt_trans hp.2.2 hhi
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])).ne'
  have hcot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.2) / Real.sin (Real.pi * p.2))
      (Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ)) :=
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd)).contDiffOn.div
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).contDiffOn
      hsin_ne
  unfold Function.uncurry F_cot
  exact contDiffOn_const.mul
    (contDiff_fst.neg.contDiffOn.add
      (((contDiffOn_const.mul hcot).add contDiffOn_const).div_const 4))

private lemma hasDerivAt_F_cot_c (c s : ℝ) :
    HasDerivAt (fun c' => F_cot c' s) (-2 * Real.pi) c := by
  unfold F_cot
  have h := ((hasDerivAt_id c).neg.add_const
    ((Real.pi * Real.exp (-2) * (Real.cos (Real.pi * s) / Real.sin (Real.pi * s)) + C0_const) / 4)).const_mul
    (2 * Real.pi)
  exact h.congr_deriv (by ring)

/-- Build a `BandInput` for System 1 around `s₀ = 13/14` directly from `system1_averaged_package`. -/
private noncomputable def mkBandInputSys1Pos
    (N₀ : ℕ) (hN₀ : 20 ≤ N₀)
    (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
    (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((13 / 14 : ℝ) - δ) (13 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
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
      (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c))
    (hck : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((13 / 14 : ℝ) - δ) (13 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
      (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (etaN N) ^ 2 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
      (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7))
    (htend : ∀ k l : ℕ, TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
      (fun p : ℝ × ℝ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_alt c s) p.1) p.2)
      atTop (Ioo ((13 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (13 / 14 + radQ (1 / 168) 8 / 4) ×ˢ
        Ioo (c_star_alt - radQ (1 / 168) 8 / 4) (c_star_alt + radQ (1 / 168) 8 / 4))) :
    BandInput where
  s₀ := 13 / 14
  c₀ := c_star_alt
  δ := radQ (1 / 168) 8 / 4
  hδ := delta_sys_bounds.1
  hs₀_lo := by linarith [delta_sys_bounds.2]
  hs₀_hi := by linarith [delta_sys_bounds.2]
  F_lim := F_alt
  hFlim_cd := contDiffOn_F_alt (by linarith [delta_sys_bounds.2]) (by linarith [delta_sys_bounds.2])
  hFlim_zero := F_alt_zero_13_14
  hFlim_ds_neg := deriv_F_alt_13_14_neg
  a_c := -2 * Real.pi
  ha_c_ne := mul_ne_zero (by norm_num) Real.pi_ne_zero
  hFlim_dc c _ s _ := hasDerivAt_F_alt_c c s
  N₀ := N₀
  hN₀ := hN₀
  Δφ := Δφ
  Δs := Δs
  Bφ := Bφ
  Bs := Bs
  Rφ := Rφ
  Rs := Rs
  hsmooth_per := hsmooth
  hck_bounds := hck
  htend_Bs := htend

/-- Build a `BandInput` for time-and-angle-reversed System 1 around `s₀ = 1/14`. -/
private noncomputable def mkBandInputSys1Rev
    (N₀ : ℕ) (hN₀ : 20 ≤ N₀)
    (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
    (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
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
      (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c))
    (hck : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
      (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (etaN N) ^ 2 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
      (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7))
    (htend : ∀ k l : ℕ, TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
      (fun p : ℝ × ℝ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_alt c s) p.1) p.2)
      atTop (Ioo ((1 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (1 / 14 + radQ (1 / 168) 8 / 4) ×ˢ
        Ioo (c_star_alt - radQ (1 / 168) 8 / 4) (c_star_alt + radQ (1 / 168) 8 / 4))) :
    BandInput where
  s₀ := 1 / 14
  c₀ := c_star_alt
  δ := radQ (1 / 168) 8 / 4
  hδ := delta_sys_bounds.1
  hs₀_lo := by linarith [delta_sys_bounds.2]
  hs₀_hi := by linarith [delta_sys_bounds.2]
  F_lim c s := -F_alt c s
  hFlim_cd := (contDiffOn_F_alt (by linarith [delta_sys_bounds.2]) (by linarith [delta_sys_bounds.2])).neg
  hFlim_zero := by rw [F_alt_zero_1_14, neg_zero]
  hFlim_ds_neg := by
    have h := deriv_F_alt_1_14_pos
    rw [show deriv (fun s => -F_alt c_star_alt s) (1 / 14 : ℝ) = -deriv (F_alt c_star_alt) (1 / 14 : ℝ) by
      exact deriv.neg]
    linarith
  a_c := 2 * Real.pi
  ha_c_ne := two_pi_ne_zero
  hFlim_dc c _ s _ := (hasDerivAt_F_alt_c c s).neg.congr_deriv (by ring)
  N₀ := N₀
  hN₀ := hN₀
  Δφ N θ x s c := -Δφ N (-θ) (-x) s c
  Δs N θ x s c := Δs N (-θ) (-x) s c
  Bφ := Bφ
  Bs N s c := -Bs N s c
  Rφ N θ x s c := Rφ N (-θ) (-x) s c
  Rs N θ x s c := -Rs N (-θ) (-x) s c
  hsmooth_per N hN := by
    obtain ⟨hΔφ, hΔs, hRφ, hRs, hBφ, hBs, hperΔφ, hperΔs, hperRφ, hperRs⟩ := hsmooth N hN
    let δ := radQ (1 / 168) 8 / 4
    let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
    let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
    let Dom4 : Set (EuclideanSpace ℝ (Fin 4)) := {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c}
    have hmap4 : MapsTo euc4NegΘX Dom4 Dom4 := fun p hp => by
      simpa [Dom4, euc4NegΘX] using hp
    have hcomp4 : ∀ (g : ℝ → ℝ → ℝ → ℝ → ℝ),
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => g (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 →
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => g (-p.ofLp 0) (-p.ofLp 1) (p.ofLp 2) (p.ofLp 3)) Dom4 := by
      intro g hg
      have hcd := hg.comp (euc4NegΘX.contDiff.contDiffOn (s := Dom4)) hmap4
      simpa [Function.comp_def, euc4NegΘX] using hcd
    refine ⟨(hcomp4 (Δφ N) hΔφ).neg, hcomp4 (Δs N) hΔs, hcomp4 (Rφ N) hRφ,
      (hcomp4 (Rs N) hRs).neg, hBφ, hBs.neg, ?_, ?_, ?_, ?_⟩
    · intro θ x s c
      constructor
      · rw [neg_add, ← sub_eq_add_neg]; exact congrArg Neg.neg (per_sub_two_pi (f := fun a => Δφ N a (-x) s c) (fun a => (hperΔφ a (-x) s c).1) (-θ))
      · rw [neg_add, ← sub_eq_add_neg]; exact congrArg Neg.neg (per_sub_two_pi (f := fun a => Δφ N (-θ) a s c) (fun a => (hperΔφ (-θ) a s c).2) (-x))
    · intro θ x s c
      constructor
      · rw [neg_add, ← sub_eq_add_neg]; exact per_sub_two_pi (f := fun a => Δs N a (-x) s c) (fun a => (hperΔs a (-x) s c).1) (-θ)
      · rw [neg_add, ← sub_eq_add_neg]; exact per_sub_two_pi (f := fun a => Δs N (-θ) a s c) (fun a => (hperΔs (-θ) a s c).2) (-x)
    · intro θ x s c
      constructor
      · rw [neg_add, ← sub_eq_add_neg]; exact per_sub_two_pi (f := fun a => Rφ N a (-x) s c) (fun a => (hperRφ a (-x) s c).1) (-θ)
      · rw [neg_add, ← sub_eq_add_neg]; exact per_sub_two_pi (f := fun a => Rφ N (-θ) a s c) (fun a => (hperRφ (-θ) a s c).2) (-x)
    · intro θ x s c
      constructor
      · rw [neg_add, ← sub_eq_add_neg]; exact congrArg Neg.neg (per_sub_two_pi (f := fun a => Rs N a (-x) s c) (fun a => (hperRs a (-x) s c).1) (-θ))
      · rw [neg_add, ← sub_eq_add_neg]; exact congrArg Neg.neg (per_sub_two_pi (f := fun a => Rs N (-θ) a s c) (fun a => (hperRs (-θ) a s c).2) (-x))
  hck_bounds k := by
    obtain ⟨C_k, hCk_nn, hCk⟩ := hck k
    refine ⟨C_k, hCk_nn, fun N hN => ?_⟩
    obtain ⟨hB, hR⟩ := hCk N hN
    obtain ⟨hΔφ, hΔs, hRφ, hRs, _, _, _, _, _, _⟩ := hsmooth N hN
    let δ := radQ (1 / 168) 8 / 4
    let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
    let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
    let W3 : Set (EuclideanSpace ℝ (Fin 3)) := {p | p.ofLp 1 ∈ U_s ∧ p.ofLp 2 ∈ U_c}
    have hW3_open : IsOpen W3 :=
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)
    have hslice_cd : ∀ (θ : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ),
        ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => g (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3))
          {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c} →
        ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => g θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) W3 := by
      intro θ g hg
      let emb : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
        fun q => WithLp.toLp 2 ![θ, q.ofLp 0, q.ofLp 1, q.ofLp 2]
      have hemb : ContDiff ℝ ∞ emb := by
        apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
        rw [contDiff_pi]
        intro i; fin_cases i
        · exact contDiff_const
        · exact (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      have hcomp := (hg.of_le (by simp)).comp (hemb.contDiffOn (s := W3)) (fun q hq => by simpa [emb, W3] using hq)
      simpa [Function.comp_def, emb] using hcomp
    have hcomp_bd : ∀ (θ : ℝ) (g : ℝ → ℝ → ℝ → ℝ → ℝ) (B : ℝ),
        ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) W3 →
        (∀ p : EuclideanSpace ℝ (Fin 3), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ B) →
        ∀ p : EuclideanSpace ℝ (Fin 3), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
          ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (-q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ B := by
      intro θ g B hcd hbd p hp1 hp2
      have hfun : (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (-q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) =
          (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ∘ euc3NegX := by
        funext q; simp [euc3NegX]
      rw [hfun]
      have hp' : euc3NegX p ∈ W3 := by simpa [W3, euc3NegX] using And.intro hp1 hp2
      have h1 := norm_iteratedFDeriv_comp_clm_mul euc3NegX hW3_open hcd hp' k
      have hpow : ‖euc3NegX‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_euc3NegX_le
      have h2 := hbd (euc3NegX p) hp'.1 hp'.2
      calc ‖iteratedFDeriv ℝ k ((fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ∘ euc3NegX) p‖
          ≤ ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) (euc3NegX p)‖ *
              ‖euc3NegX‖ ^ k := h1
        _ ≤ ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => g (-θ) (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) (euc3NegX p)‖ * 1 :=
            mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
        _ ≤ B := by rw [mul_one]; exact h2
    refine ⟨fun p hp0 hp1 => ?_, fun θ p hp1 hp2 => ?_⟩
    · refine ⟨(hB p hp0 hp1).1, ?_⟩
      rw [norm_iteratedFDeriv_neg_fun]
      exact (hB p hp0 hp1).2
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [norm_iteratedFDeriv_neg_fun]
        exact hcomp_bd θ (Δφ N) (C_k * etaN N) (hslice_cd (-θ) (Δφ N) hΔφ)
          (fun q hq1 hq2 => (hR (-θ) q hq1 hq2).1) p hp1 hp2
      · exact hcomp_bd θ (Δs N) (C_k * etaN N) (hslice_cd (-θ) (Δs N) hΔs)
          (fun q hq1 hq2 => (hR (-θ) q hq1 hq2).2.1) p hp1 hp2
      · exact hcomp_bd θ (Rφ N) (C_k * (etaN N) ^ 7) (hslice_cd (-θ) (Rφ N) hRφ)
          (fun q hq1 hq2 => (hR (-θ) q hq1 hq2).2.2.1) p hp1 hp2
      · rw [norm_iteratedFDeriv_neg_fun]
        exact hcomp_bd θ (Rs N) (C_k * (etaN N) ^ 7) (hslice_cd (-θ) (Rs N) hRs)
          (fun q hq1 hq2 => (hR (-θ) q hq1 hq2).2.2.2) p hp1 hp2
  htend_Bs k l := by
    have h := tendstoUniformlyOn_neg (htend k l)
    have h1 : ∀ N (p : ℝ × ℝ),
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * (-Bs N s c) / muN N) p.1) p.2 =
        -iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2 := by
      intro N p
      have hinner : ∀ c, iteratedDeriv k (fun s => 2 * Real.pi * (-Bs N s c) / muN N) p.1 =
          -iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1 := fun c => by
        have hfun : (fun s => 2 * Real.pi * (-Bs N s c) / muN N) =
            (fun s => -(2 * Real.pi * Bs N s c / muN N)) := by funext s; ring
        rw [hfun, iteratedDeriv_neg_fun]
      simp_rw [hinner]
      exact iteratedDeriv_neg_fun l _ p.2
    have h2 : ∀ p : ℝ × ℝ,
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => -F_alt c s) p.1) p.2 =
        -iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_alt c s) p.1) p.2 := by
      intro p
      have hinner : ∀ c, iteratedDeriv k (fun s => -F_alt c s) p.1 =
          -iteratedDeriv k (fun s => F_alt c s) p.1 := fun c => iteratedDeriv_neg_fun k (F_alt c) p.1
      simp_rw [hinner]
      exact iteratedDeriv_neg_fun l _ p.2
    simpa only [h1, h2] using h

/-- Build a `BandInput` for System 2 around `s₀ = 13/14` directly from `system2_averaged_package`. -/
private noncomputable def mkBandInputSys2
    (N₀ : ℕ) (hN₀ : 40 ≤ N₀)
    (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
    (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((13 / 14 : ℝ) - δ) (13 / 14 + δ)
      let U_c := Ioo (c_star_cot - δ) (c_star_cot + δ)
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
      (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c))
    (hck : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((13 / 14 : ℝ) - δ) (13 / 14 + δ)
      let U_c := Ioo (c_star_cot - δ) (c_star_cot + δ)
      (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (etaN N) ^ 2 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
      (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7))
    (htend : ∀ k l : ℕ, TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
      (fun p : ℝ × ℝ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cot c s) p.1) p.2)
      atTop (Ioo ((13 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (13 / 14 + radQ (1 / 168) 8 / 4) ×ˢ
        Ioo (c_star_cot - radQ (1 / 168) 8 / 4) (c_star_cot + radQ (1 / 168) 8 / 4))) :
    BandInput where
  s₀ := 13 / 14
  c₀ := c_star_cot
  δ := radQ (1 / 168) 8 / 4
  hδ := delta_sys_bounds.1
  hs₀_lo := by linarith [delta_sys_bounds.2]
  hs₀_hi := by linarith [delta_sys_bounds.2]
  F_lim := F_cot
  hFlim_cd := contDiffOn_F_cot (by linarith [delta_sys_bounds.2]) (by linarith [delta_sys_bounds.2])
  hFlim_zero := F_cot_zero_13_14
  hFlim_ds_neg := deriv_F_cot_neg c_star_cot ⟨by norm_num, by norm_num⟩
  a_c := -2 * Real.pi
  ha_c_ne := mul_ne_zero (by norm_num) Real.pi_ne_zero
  hFlim_dc c _ s _ := hasDerivAt_F_cot_c c s
  N₀ := N₀
  hN₀ := by omega
  Δφ := Δφ
  Δs := Δs
  Bφ := Bφ
  Bs := Bs
  Rφ := Rφ
  Rs := Rs
  hsmooth_per := hsmooth
  hck_bounds := hck
  htend_Bs := htend

/-! ### 3. Turning Forward and Reversed `BandOutput` into `SuspensionData` -/

/-- Convert `ContDiffOn ℝ ⊤` on `EuclideanSpace ℝ (Fin 4)` into `ContDiffOn ℝ ∞` on `ℝ × ℝ × ℝ`
with fixed parameter `c`. -/
private lemma contDiffOn_fix_c_4 {f : ℝ → ℝ → ℝ → ℝ → ℝ} {U_s U_c : Set ℝ} {c : ℝ}
    (hc : c ∈ U_c)
    (hf : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3))
      {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c})
    {s_lo s_hi : ℝ} (hsub : Ioo s_lo s_hi ⊆ U_s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2 c) {p | p.2.2 ∈ Ioo s_lo s_hi} := by
  let emb : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2, c]
  have hemb : ContDiff ℝ ∞ emb := by
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd
    · exact contDiff_snd.comp contDiff_snd
    · exact contDiff_const
  have hcomp := (hf.of_le (by simp)).comp (hemb.contDiffOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo s_lo s_hi}))
    (fun p hp => by simpa [emb] using And.intro (hsub hp) hc)
  simpa [Function.comp_def, emb] using hcomp

/-- Convert `ContDiffOn ℝ ⊤` on `EuclideanSpace ℝ (Fin 2)` into `ContDiffOn ℝ ∞` on `ℝ × ℝ × ℝ`
(depending only on `s`) with fixed parameter `c`. -/
private lemma contDiffOn_fix_c_2 {f : ℝ → ℝ → ℝ} {U_s U_c : Set ℝ} {c : ℝ}
    (hc : c ∈ U_c)
    (hf : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) => f (p.ofLp 0) (p.ofLp 1))
      {p | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c})
    {s_lo s_hi : ℝ} (hsub : Ioo s_lo s_hi ⊆ U_s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.2.2 c) {p | p.2.2 ∈ Ioo s_lo s_hi} := by
  let emb : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p => WithLp.toLp 2 ![p.2.2, c]
  have hemb : ContDiff ℝ ∞ emb := by
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact contDiff_snd.comp contDiff_snd
    · exact contDiff_const
  have hcomp := (hf.of_le (by simp)).comp (hemb.contDiffOn (s := {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo s_lo s_hi}))
    (fun p hp => by simpa [emb] using And.intro (hsub hp) hc)
  simpa [Function.comp_def, emb] using hcomp

/-- Direct forward `BandOutput` → `SuspensionData chart` + forward strip contraction. -/
private lemma exists_suspension_of_fwd_band {n : ℕ} {M : Set (Euc n)}
    (I : BandInput) (B : BandOutput I)
    (chart : CollarChart n M)
    (N : ℕ) (hN : B.N_band ≤ N)
    (c : ℝ) (hc : c ∈ Icc (I.c₀ - B.δ₁) (I.c₀ + B.δ₁))
    (hdioph : IsDioph1D ((N : ℝ) ^ 2) (B.α N c))
    (hpush : ∀ {x s : ℝ → ℝ} {θ : ℝ}, s θ ∈ Ioo (I.s₀ - I.δ) (I.s₀ + I.δ) →
      HasDerivAt x (2 * (N : ℝ) + s θ + I.Bφ N (s θ) c + I.Rφ N θ (x θ) (s θ) c) θ →
      HasDerivAt s (I.Bs N (s θ) c + I.Rs N θ (x θ) (s θ) c) θ →
      let φ := fun τ => x τ + I.Δφ N τ (x τ) (s τ) c
      let r := fun τ => 1 / (2 * (N : ℝ) + s τ + I.Δs N τ (x τ) (s τ) c)
      HasDerivAt φ (chart.F_φ θ (φ θ) (r θ)) θ ∧ HasDerivAt r (chart.F_r θ (φ θ) (r θ)) θ) :
    ∃ (D : SuspensionData chart) (q : ℝ),
      D.N = N ∧ D.s_lo = I.s₀ - I.δ / 2 ∧ D.s_hi = I.s₀ + I.δ / 2 ∧
      0 < q ∧ q < 1 ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂) ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → |D.S_ret u s - D.h (D.X_ret u s)| ≤ q * |s - D.h u|) := by
  have hN_ge_N0 : I.N₀ ≤ N := le_trans (le_trans (le_max_left _ _) B.hN_band_ge) hN
  have hN_ge_20 : 20 ≤ N := le_trans (le_trans (le_max_right _ _) B.hN_band_ge) hN
  have hc_Uc : c ∈ Ioo (I.c₀ - I.δ) (I.c₀ + I.δ) :=
    ⟨by linarith [hc.1, B.hδ₁_le, I.hδ], by linarith [hc.2, B.hδ₁_le, I.hδ]⟩
  have hsub_s : Ioo (I.s₀ - I.δ / 2) (I.s₀ + I.δ / 2) ⊆ Ioo (I.s₀ - I.δ) (I.s₀ + I.δ) :=
    fun s hs => ⟨by linarith [hs.1, I.hδ], by linarith [hs.2, I.hδ]⟩
  obtain ⟨hΔφ_cd, hΔs_cd, hRφ_cd, hRs_cd, hBφ_cd, hBs_cd, hperΔφ, hperΔs, hperRφ, hperRs⟩ :=
    I.hsmooth_per N hN_ge_N0
  obtain ⟨s₁, s₂, δ_s, q, x_sol, s_sol, h, H,
    hs_lo_δ, hs₁_lt, hs_hi_δ, hδ_s_nn, hq0, hq1,
    hΔ_lip, hΔs_bd, hx_cd, hs_cd, hsol_zero, hsol_mem_in, hsol_ode, hsol_equiv,
    hh_cd, hh_per, hh_mem, hh_slice, hh_inv, hφ_mono, hret_contr,
    hH_cd, hH_equiv, hH_pos, hH_conj⟩ := B.dioph_data N hN c hc hdioph
  have hN_r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_20
  have h2N_pos : 0 < 2 * (N : ℝ) + (I.s₀ - I.δ / 2) := by linarith [I.hs₀_lo, I.hδ]
  have h2N_small : 1 / (2 * (N : ℝ) + (I.s₀ - I.δ / 2)) < 1 / 4 := by
    rw [one_div_lt_one_div h2N_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [I.hs₀_lo, I.hδ]
  let D : SuspensionData chart :=
    { N := N
      s_lo := I.s₀ - I.δ / 2
      s_hi := I.s₀ + I.δ / 2
      s₁ := s₁
      s₂ := s₂
      δ_s := δ_s
      hs_lo_lt := by linarith
      hs₁_lt := hs₁_lt
      hs₂_lt := by linarith
      hδ_s_nn := hδ_s_nn
      hs_lo_δ := hs_lo_δ
      hs_hi_δ := hs_hi_δ
      h2N_pos := h2N_pos
      h2N_small := h2N_small
      V_x := fun θ x s => 2 * (N : ℝ) + s + I.Bφ N s c + I.Rφ N θ x s c
      V_s := fun θ x s => I.Bs N s c + I.Rs N θ x s c
      hVx_smooth :=
        ((contDiffOn_const.add (contDiff_snd.comp contDiff_snd).contDiffOn).add
          (contDiffOn_fix_c_2 hc_Uc hBφ_cd hsub_s)).add
          (contDiffOn_fix_c_4 hc_Uc hRφ_cd hsub_s)
      hVs_smooth :=
        (contDiffOn_fix_c_2 hc_Uc hBs_cd hsub_s).add (contDiffOn_fix_c_4 hc_Uc hRs_cd hsub_s)
      hV_per := fun θ x s _ =>
        ⟨by rw [(hperRφ θ x s c).1], by rw [(hperRφ θ x s c).2],
         by rw [(hperRs θ x s c).1], by rw [(hperRs θ x s c).2]⟩
      x_sol := x_sol
      s_sol := s_sol
      hx_sol_smooth := hx_cd
      hs_sol_smooth := hs_cd
      hsol_zero := hsol_zero
      hsol_mem := fun θ x₀ s₀ hθ hs₀ =>
        let hm := hsol_mem_in θ x₀ s₀ hθ hs₀
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      hsol_mem_inner := hsol_mem_in
      hsol_ode := hsol_ode
      hsol_equiv := hsol_equiv
      Δφ := fun θ x s => I.Δφ N θ x s c
      Δs := fun θ x s => I.Δs N θ x s c
      hΔφ_smooth := contDiffOn_fix_c_4 hc_Uc hΔφ_cd hsub_s
      hΔs_smooth := contDiffOn_fix_c_4 hc_Uc hΔs_cd hsub_s
      hΔ_per := fun θ x s _ =>
        ⟨(hperΔφ θ x s c).1, (hperΔφ θ x s c).2, (hperΔs θ x s c).1, (hperΔs θ x s c).2⟩
      hΔ_lip := hΔ_lip
      hΔs_bd := hΔs_bd
      hpush_ode := fun hs hdx hds => hpush (hsub_s hs) hdx hds
      h := h
      hh_smooth := hh_cd
      hh_per := hh_per
      hh_mem := hh_mem
      hh_slice_mem := hh_slice
      hh_inv := hh_inv
      hφ_graph_mono := hφ_mono
      α := B.α N c
      M₀ := (N : ℝ) ^ 2
      hM₀ := by nlinarith
      hdioph := hdioph
      H := H
      hH_smooth := hH_cd
      hH_equiv := hH_equiv
      hH_deriv_pos := hH_pos
      hH_conj := hH_conj }
  exact ⟨D, q, rfl, rfl, rfl, hq0, hq1,
    fun u s hs => (hret_contr u s hs).1,
    fun u s hs => (hret_contr u s hs).2⟩

/-- Reversed `BandOutput` (for System 1 at `s₀ = 1/14`) → forward-time `SuspensionData (collarChart1 c)`
with **backward** strip contraction (`q < 1`). -/
private lemma exists_suspension_of_rev_sys1_band
    (N₀ : ℕ) (hN₀ : 20 ≤ N₀)
    (Δφ Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (Bφ Bs : ℕ → ℝ → ℝ → ℝ)
    (Rφ Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (hsmooth : ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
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
      (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c))
    (hck : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
      let δ := radQ (1 / 168) 8 / 4
      let U_s := Ioo ((1 / 14 : ℝ) - δ) (1 / 14 + δ)
      let U_c := Ioo (c_star_alt - δ) (c_star_alt + δ)
      (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ U_s → p.ofLp 1 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (etaN N) ^ 2 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
      (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ U_s → p.ofLp 2 ∈ U_c →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7 ∧
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7))
    (htend : ∀ k l : ℕ, TendstoUniformlyOn
      (fun (N : ℕ) (p : ℝ × ℝ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
      (fun p : ℝ × ℝ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_alt c s) p.1) p.2)
      atTop (Ioo ((1 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (1 / 14 + radQ (1 / 168) 8 / 4) ×ˢ
        Ioo (c_star_alt - radQ (1 / 168) 8 / 4) (c_star_alt + radQ (1 / 168) 8 / 4)))
    (B : BandOutput (mkBandInputSys1Rev N₀ hN₀ Δφ Δs Bφ Bs Rφ Rs hsmooth hck htend))
    (N : ℕ) (hN : B.N_band ≤ N)
    (c : ℝ) (hc : c ∈ Icc (c_star_alt - B.δ₁) (c_star_alt + B.δ₁))
    (hdioph : IsDioph1D ((N : ℝ) ^ 2) (B.α N c))
    (hpush : ∀ {x s : ℝ → ℝ} {θ : ℝ},
      s θ ∈ Ioo ((1 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (1 / 14 + radQ (1 / 168) 8 / 4) →
      HasDerivAt x (2 * (N : ℝ) + s θ + Bφ N (s θ) c + Rφ N θ (x θ) (s θ) c) θ →
      HasDerivAt s (Bs N (s θ) c + Rs N θ (x θ) (s θ) c) θ →
      let φ := fun τ => x τ + Δφ N τ (x τ) (s τ) c
      let r := fun τ => 1 / (2 * (N : ℝ) + s τ + Δs N τ (x τ) (s τ) c)
      HasDerivAt φ ((collarChart1 c).F_φ θ (φ θ) (r θ)) θ ∧
      HasDerivAt r ((collarChart1 c).F_r θ (φ θ) (r θ)) θ) :
    ∃ (D : SuspensionData (collarChart1 c)) (q : ℝ),
      D.N = N ∧ D.s_lo = (1 / 14 : ℝ) - radQ (1 / 168) 8 / 8 ∧
      D.s_hi = (1 / 14 : ℝ) + radQ (1 / 168) 8 / 8 ∧
      0 < q ∧ q < 1 ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂) ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → |D.S_bwd u s - D.h (D.X_bwd u s)| ≤ q * |s - D.h u|) := by
  let I := mkBandInputSys1Rev N₀ hN₀ Δφ Δs Bφ Bs Rφ Rs hsmooth hck htend
  have hN_ge_N0 : N₀ ≤ N := by
    change I.N₀ ≤ N
    exact le_trans (le_trans (le_max_left _ _) B.hN_band_ge) hN
  have hN_ge_20 : 20 ≤ N := le_trans (le_trans (le_max_right _ _) B.hN_band_ge) hN
  have hδ_pos : 0 < radQ (1 / 168) 8 / 4 := delta_sys_bounds.1
  have hδ_lt : radQ (1 / 168) 8 / 4 < 1 / 100 := delta_sys_bounds.2
  have hδ₁_le : B.δ₁ ≤ radQ (1 / 168) 8 / 4 / 4 := B.hδ₁_le
  have hc_Uc : c ∈ Ioo (c_star_alt - radQ (1 / 168) 8 / 4) (c_star_alt + radQ (1 / 168) 8 / 4) :=
    ⟨by linarith [hc.1, hδ₁_le], by linarith [hc.2, hδ₁_le]⟩
  let s_lo : ℝ := (1 / 14 : ℝ) - radQ (1 / 168) 8 / 8
  let s_hi : ℝ := (1 / 14 : ℝ) + radQ (1 / 168) 8 / 8
  have hslo_eq : (1 / 14 : ℝ) - radQ (1 / 168) 8 / 4 / 2 = s_lo := by dsimp only [s_lo]; ring
  have hshi_eq : (1 / 14 : ℝ) + radQ (1 / 168) 8 / 4 / 2 = s_hi := by dsimp only [s_hi]; ring
  have hsub_s : Ioo s_lo s_hi ⊆ Ioo ((1 / 14 : ℝ) - radQ (1 / 168) 8 / 4) (1 / 14 + radQ (1 / 168) 8 / 4) :=
    fun s hs => ⟨by dsimp only [s_lo] at hs; linarith [hs.1], by dsimp only [s_hi] at hs; linarith [hs.2]⟩
  obtain ⟨hΔφ_cd, hΔs_cd, hRφ_cd, hRs_cd, hBφ_cd, hBs_cd, hperΔφ, hperΔs, hperRφ, hperRs⟩ :=
    hsmooth N hN_ge_N0
  obtain ⟨s₁, s₂, δ_s, q, x_rev, s_rev, h_rev, H_rev,
    hs_lo_δ, hs₁_lt, hs_hi_δ, hδ_s_nn, hq0, hq1,
    hΔ_lip_rev, hΔs_bd_rev, hx_rev_cd, hs_rev_cd, hrev_zero, hrev_mem_in, hrev_ode, hrev_equiv,
    hh_rev_cd, hh_rev_per, hh_rev_mem, hh_rev_slice, hh_rev_inv, hφ_rev_mono, hret_rev_contr,
    hH_rev_cd, hH_rev_equiv, hH_rev_pos, hH_rev_conj⟩ := B.dioph_data N hN c hc hdioph
  dsimp only [I, mkBandInputSys1Rev] at hs_lo_δ hs_hi_δ hΔs_bd_rev hx_rev_cd hs_rev_cd hrev_zero hrev_mem_in
  rw [hslo_eq] at hs_lo_δ hΔs_bd_rev hx_rev_cd hs_rev_cd hrev_zero hrev_mem_in
  rw [hshi_eq] at hs_hi_δ hΔs_bd_rev hx_rev_cd hs_rev_cd hrev_zero hrev_mem_in
  -- Define forward-time objects by undoing the time-and-angle reversal:
  let x_sol : ℝ → ℝ → ℝ → ℝ := fun θ x₀ s₀ => -x_rev (-θ) (-x₀) s₀
  let s_sol : ℝ → ℝ → ℝ → ℝ := fun θ x₀ s₀ => s_rev (-θ) (-x₀) s₀
  let h : ℝ → ℝ := fun u => h_rev (-u)
  let H : ℝ → ℝ := fun u => -H_rev (-u)
  -- Reversed ODE vector field (C^∞ on `W_rev = ℝ × ℝ × Ioo s_lo s_hi`) for ODE uniqueness:
  let V_rev : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (1, 2 * (N : ℝ) + p.2.2 + Bφ N p.2.2 c + Rφ N (-p.1) (-p.2.1) p.2.2 c,
     -Bs N p.2.2 c - Rs N (-p.1) (-p.2.1) p.2.2 c)
  let W_rev : Set (ℝ × ℝ × ℝ) := {p | p.2.2 ∈ Ioo s_lo s_hi}
  have hW_rev_open : IsOpen W_rev := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hneg3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (-p.1, -p.2.1, p.2.2)) :=
    contDiff_fst.neg.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk (contDiff_snd.comp contDiff_snd))
  have hV_rev_cd : ContDiffOn ℝ 1 V_rev W_rev := by
    have hRφ_c := (contDiffOn_fix_c_4 hc_Uc hRφ_cd hsub_s).comp hneg3.contDiffOn (fun p (hp : p ∈ W_rev) => hp)
    have hRs_c := (contDiffOn_fix_c_4 hc_Uc hRs_cd hsub_s).comp hneg3.contDiffOn (fun p (hp : p ∈ W_rev) => hp)
    have hBφ_c := contDiffOn_fix_c_2 hc_Uc hBφ_cd hsub_s
    have hBs_c := contDiffOn_fix_c_2 hc_Uc hBs_cd hsub_s
    have hcd_inf : ContDiffOn ℝ ∞ V_rev W_rev :=
      contDiffOn_const.prodMk
        ((((contDiffOn_const.add (contDiff_snd.comp contDiff_snd).contDiffOn).add hBφ_c).add hRφ_c).prodMk
          (hBs_c.neg.sub hRs_c))
    exact hcd_inf.of_le (by simp)
  -- Key backward-to-forward return identity on the invariant curve `h_rev`:
  -- For any `w₀, w₁` with `w₁ = x_rev (2π) (2π w₀) (h_rev w₀) / (2π)`, we have
  -- `x_rev (-2π) (2π w₁) (h_rev w₁) = 2π w₀` and `s_rev (-2π) (2π w₁) (h_rev w₁) = h_rev w₀`!
  have hrev_inv_ret : ∀ w₀ : ℝ,
      let w₁ := x_rev (2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀) / (2 * Real.pi)
      x_rev (-(2 * Real.pi)) (2 * Real.pi * w₁) (h_rev w₁) = 2 * Real.pi * w₀ ∧
      s_rev (-(2 * Real.pi)) (2 * Real.pi * w₁) (h_rev w₁) = h_rev w₀ := by
    intro w₀
    set w₁ := x_rev (2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀) / (2 * Real.pi)
    have hw₁_x : 2 * Real.pi * w₁ = x_rev (2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀) :=
      mul_div_cancel₀ _ two_pi_ne_zero
    have hw₁_s : h_rev w₁ = s_rev (2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀) := (hh_rev_inv w₀).symm
    have hm0 : h_rev w₀ ∈ Icc s₁ s₂ := Ioo_subset_Icc_self (hh_rev_mem w₀)
    have hm1 : h_rev w₁ ∈ Icc s₁ s₂ := Ioo_subset_Icc_self (hh_rev_mem w₁)
    have hm0_ioo : h_rev w₀ ∈ Ioo s_lo s_hi := ⟨by linarith [hs_lo_δ, hδ_s_nn, hm0.1], by linarith [hs_hi_δ, hδ_s_nn, hm0.2]⟩
    have hm1_ioo : h_rev w₁ ∈ Ioo s_lo s_hi := ⟨by linarith [hs_lo_δ, hδ_s_nn, hm1.1], by linarith [hs_hi_δ, hδ_s_nn, hm1.2]⟩
    let γ₁ : ℝ → ℝ × ℝ × ℝ := fun τ =>
      (τ, x_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀),
          s_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀))
    let γ₂ : ℝ → ℝ × ℝ × ℝ := fun τ =>
      (τ, x_rev τ (2 * Real.pi * w₁) (h_rev w₁), s_rev τ (2 * Real.pi * w₁) (h_rev w₁))
    have hγ₁_ode : ∀ τ, |τ + 2 * Real.pi| ≤ 3 * Real.pi →
        γ₁ τ ∈ W_rev ∧ HasDerivAt γ₁ (V_rev (γ₁ τ)) τ := by
      intro τ hτ
      have hmin := hrev_mem_in (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀) hτ hm0
      have hW : γ₁ τ ∈ W_rev := ⟨by linarith [hmin.1, hδ_s_nn], by linarith [hmin.2, hδ_s_nn]⟩
      have ⟨hdx, hds⟩ := hrev_ode (2 * Real.pi * w₀) (h_rev w₀) hm0 (τ + 2 * Real.pi) hτ
      have hsh : HasDerivAt (fun a => a + 2 * Real.pi) 1 τ := by simpa using (hasDerivAt_id τ).add_const (2 * Real.pi)
      have hdx' := (hdx.scomp τ hsh)
      have hds' := (hds.scomp τ hsh)
      refine ⟨hW, (HasFDerivAt.hasDerivAt ((hasDerivAt_id τ).prodMk (hdx'.prodMk hds'))).congr_deriv ?_⟩
      have hτ_per : -(τ + 2 * Real.pi) + 2 * Real.pi = -τ := by ring
      have hper1 : Rφ N (-(τ + 2 * Real.pi)) (-x_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀))
          (s_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀)) c =
          Rφ N (-τ) (-x_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀))
          (s_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀)) c := by
        rw [← hτ_per]; exact (hperRφ (-(τ + 2 * Real.pi)) _ _ c).1.symm
      have hper2 : Rs N (-(τ + 2 * Real.pi)) (-x_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀))
          (s_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀)) c =
          Rs N (-τ) (-x_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀))
          (s_rev (τ + 2 * Real.pi) (2 * Real.pi * w₀) (h_rev w₀)) c := by
        rw [← hτ_per]; exact (hperRs (-(τ + 2 * Real.pi)) _ _ c).1.symm
      dsimp only [V_rev, γ₁, I, mkBandInputSys1Rev]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, hper1, hper2]
      exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    have hγ₂_ode : ∀ τ, |τ| ≤ 3 * Real.pi →
        γ₂ τ ∈ W_rev ∧ HasDerivAt γ₂ (V_rev (γ₂ τ)) τ := by
      intro τ hτ
      have hmin := hrev_mem_in τ (2 * Real.pi * w₁) (h_rev w₁) hτ hm1
      have hW : γ₂ τ ∈ W_rev := ⟨by linarith [hmin.1, hδ_s_nn], by linarith [hmin.2, hδ_s_nn]⟩
      have ⟨hdx, hds⟩ := hrev_ode (2 * Real.pi * w₁) (h_rev w₁) hm1 τ hτ
      refine ⟨hW, (HasFDerivAt.hasDerivAt ((hasDerivAt_id τ).prodMk (hdx.prodMk hds))).congr_deriv ?_⟩
      dsimp only [V_rev, γ₂, I, mkBandInputSys1Rev]
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      exact Prod.ext rfl (Prod.ext (by ring) (by ring))
    have hγ0 : γ₁ 0 = γ₂ 0 := by
      dsimp only [γ₁, γ₂]; rw [zero_add, (hrev_zero _ _ hm1_ioo).1, (hrev_zero _ _ hm1_ioo).2, hw₁_x, hw₁_s]
    -- Step 1: ODE uniqueness on `[-π, π]` gives `γ₁ (-π) = γ₂ (-π)`.
    have hstep1 := ode_unique_Icc hW_rev_open hV_rev_cd Real.pi_pos.le
      (γ₁ := γ₁) (γ₂ := γ₂)
      (fun t ht => (hγ₁_ode t (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩)).1)
      (fun t ht => (hγ₂_ode t (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).1)
      (fun t ht => (hγ₁_ode t (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩)).2)
      (fun t ht => (hγ₂_ode t (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).2)
      hγ0 (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    -- Step 2: Shifted ODE uniqueness on `[-π, π]` for `t ↦ γ(t - π)` gives `γ₁ (-2π) = γ₂ (-2π)`.
    have hstep2 := ode_unique_Icc hW_rev_open hV_rev_cd Real.pi_pos.le
      (γ₁ := fun t => γ₁ (t - Real.pi)) (γ₂ := fun t => γ₂ (t - Real.pi))
      (fun t ht => (hγ₁_ode (t - Real.pi) (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).1)
      (fun t ht => (hγ₂_ode (t - Real.pi) (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).1)
      (fun t ht => by
        have h := (hγ₁_ode (t - Real.pi) (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).2
        have hsh : HasDerivAt (fun a => a - Real.pi) 1 t := by simpa using (hasDerivAt_id t).sub_const Real.pi
        have h' : HasDerivAt (fun a => γ₁ (a - Real.pi)) ((1 : ℝ) • V_rev (γ₁ (t - Real.pi))) t := h.scomp t hsh
        rwa [one_smul] at h')
      (fun t ht => by
        have h := (hγ₂_ode (t - Real.pi) (abs_le.mpr ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩)).2
        have hsh : HasDerivAt (fun a => a - Real.pi) 1 t := by simpa using (hasDerivAt_id t).sub_const Real.pi
        have h' : HasDerivAt (fun a => γ₂ (a - Real.pi)) ((1 : ℝ) • V_rev (γ₂ (t - Real.pi))) t := h.scomp t hsh
        rwa [one_smul] at h')
      (by simpa using hstep1) (-Real.pi) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have harg1 : -Real.pi - Real.pi + 2 * Real.pi = 0 := by ring
    have harg2 : -Real.pi - Real.pi = -(2 * Real.pi) := by ring
    have hx_eq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hstep2
    have hs_eq := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hstep2
    dsimp only [γ₁, γ₂] at hx_eq hs_eq
    rw [harg1, harg2, (hrev_zero _ _ hm0_ioo).1] at hx_eq
    rw [harg1, harg2, (hrev_zero _ _ hm0_ioo).2] at hs_eq
    exact ⟨hx_eq.symm, hs_eq.symm⟩
  -- `H_rev` is surjective (continuous, `H_rev (u + 1) = H_rev u + 1`):
  have hH_rev_surj : Function.Surjective H_rev := by
    intro y
    obtain ⟨M, hM⟩ := exists_nat_gt (|y - H_rev 0| + 1)
    have hshift : ∀ k : ℤ, H_rev (k : ℝ) = H_rev 0 + (k : ℝ) := fun k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih => push_cast at ih ⊢; rw [hH_rev_equiv, ih]; ring
      | pred m ih =>
        have h1 := hH_rev_equiv (-(m : ℝ) - 1)
        have harg : -(m : ℝ) - 1 + 1 = -(m : ℝ) := by ring
        push_cast at ih ⊢
        rw [harg, ih] at h1; linarith
    have hlo : H_rev (-(M : ℝ)) ≤ y := by
      have := hshift (-(M : ℤ)); push_cast at this; rw [this]
      linarith [(abs_le.mp (le_refl |y - H_rev 0|)).1]
    have hhi : y ≤ H_rev (M : ℝ) := by
      have := hshift (M : ℤ); push_cast at this; rw [this]
      linarith [(abs_le.mp (le_refl |y - H_rev 0|)).2]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc
      (by linarith [Nat.cast_nonneg (α := ℝ) M] : -(M : ℝ) ≤ (M : ℝ))
      hH_rev_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  -- Forward conjugacy `H (u + α) = x_sol (2π) (2π H u) (h (H u)) / (2π)` AND forward invariance `hh_inv`:
  have hH_fwd_both : ∀ u : ℝ,
      x_sol (2 * Real.pi) (2 * Real.pi * H u) (h (H u)) = 2 * Real.pi * H (u + B.α N c) ∧
      s_sol (2 * Real.pi) (2 * Real.pi * H u) (h (H u)) = h (H (u + B.α N c)) := by
    intro u
    set v := -u - B.α N c
    have hv_add : v + B.α N c = -u := by dsimp only [v]; ring
    have hconj_v : H_rev (-u) = x_rev (2 * Real.pi) (2 * Real.pi * H_rev v) (h_rev (H_rev v)) / (2 * Real.pi) := by
      rw [← hv_add]; exact hH_rev_conj v
    have hinv := hrev_inv_ret (H_rev v)
    dsimp only at hinv
    rw [← hconj_v] at hinv
    have hHu_neg : -H u = H_rev (-u) := by dsimp only [H]; ring
    have hHua_neg : -H (u + B.α N c) = H_rev v := by
      dsimp only [H, v]; rw [show -(u + B.α N c) = -u - B.α N c by ring]; ring
    dsimp only [x_sol, s_sol, h]
    rw [show -(2 * Real.pi * H u) = 2 * Real.pi * H_rev (-u) by rw [← hHu_neg]; ring, hHu_neg]
    rw [hinv.1, hinv.2]
    exact ⟨by rw [← hHua_neg]; ring, by rw [← hHua_neg]⟩
  have hN_r : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_20
  have h2N_pos : 0 < 2 * (N : ℝ) + s_lo := by dsimp only [s_lo]; linarith
  have h2N_small : 1 / (2 * (N : ℝ) + s_lo) < 1 / 4 := by
    rw [one_div_lt_one_div h2N_pos (by norm_num : (0 : ℝ) < 4)]
    dsimp only [s_lo]; linarith
  let D : SuspensionData (collarChart1 c) :=
    { N := N
      s_lo := s_lo
      s_hi := s_hi
      s₁ := s₁
      s₂ := s₂
      δ_s := δ_s
      hs_lo_lt := by linarith
      hs₁_lt := hs₁_lt
      hs₂_lt := by linarith
      hδ_s_nn := hδ_s_nn
      hs_lo_δ := hs_lo_δ
      hs_hi_δ := hs_hi_δ
      h2N_pos := h2N_pos
      h2N_small := h2N_small
      V_x := fun θ x s => 2 * (N : ℝ) + s + Bφ N s c + Rφ N θ x s c
      V_s := fun θ x s => Bs N s c + Rs N θ x s c
      hVx_smooth :=
        ((contDiffOn_const.add (contDiff_snd.comp contDiff_snd).contDiffOn).add
          (contDiffOn_fix_c_2 hc_Uc hBφ_cd hsub_s)).add
          (contDiffOn_fix_c_4 hc_Uc hRφ_cd hsub_s)
      hVs_smooth :=
        (contDiffOn_fix_c_2 hc_Uc hBs_cd hsub_s).add (contDiffOn_fix_c_4 hc_Uc hRs_cd hsub_s)
      hV_per := fun θ x s _ =>
        ⟨by rw [(hperRφ θ x s c).1], by rw [(hperRφ θ x s c).2],
         by rw [(hperRs θ x s c).1], by rw [(hperRs θ x s c).2]⟩
      x_sol := x_sol
      s_sol := s_sol
      hx_sol_smooth := (hx_rev_cd.comp
        (s := {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi})
        hneg3.contDiffOn (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)).neg
      hs_sol_smooth := hs_rev_cd.comp
        (s := {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi})
        hneg3.contDiffOn (fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩)
      hsol_zero := fun x₀ s₀ hs₀ => by
        dsimp only [x_sol, s_sol]
        rw [neg_zero, (hrev_zero (-x₀) s₀ hs₀).1, (hrev_zero (-x₀) s₀ hs₀).2, neg_neg]
        exact ⟨rfl, rfl⟩
      hsol_mem := fun θ x₀ s₀ hθ hs₀ =>
        let hm := hrev_mem_in (-θ) (-x₀) s₀ (by rwa [abs_neg]) hs₀
        ⟨by linarith [hm.1], by linarith [hm.2]⟩
      hsol_mem_inner := fun θ x₀ s₀ hθ hs₀ => hrev_mem_in (-θ) (-x₀) s₀ (by rwa [abs_neg]) hs₀
      hsol_ode := fun x₀ s₀ hs₀ θ hθ => by
        have ⟨hdx, hds⟩ := hrev_ode (-x₀) s₀ hs₀ (-θ) (by rwa [abs_neg])
        have hdx' := (hdx.scomp θ (hasDerivAt_neg θ)).neg
        have hds' := hds.scomp θ (hasDerivAt_neg θ)
        refine ⟨hdx'.congr_deriv ?_, hds'.congr_deriv ?_⟩
        · dsimp only [I, mkBandInputSys1Rev, x_sol, s_sol]; rw [neg_neg]; simp only [smul_eq_mul]; ring
        · dsimp only [I, mkBandInputSys1Rev, x_sol, s_sol]; rw [neg_neg]; simp only [smul_eq_mul]; ring
      hsol_equiv := fun θ x₀ s₀ hθ hs₀ => by
        have hθ' : |-θ| ≤ 3 * Real.pi := by rwa [abs_neg]
        have h1 := hrev_equiv (-θ) (-x₀ - 2 * Real.pi) s₀ hθ' hs₀
        rw [sub_add_cancel] at h1
        dsimp only [x_sol, s_sol]
        rw [neg_add, ← sub_eq_add_neg]
        exact ⟨by linarith [h1.1], h1.2.symm⟩
      Δφ := fun θ x s => Δφ N θ x s c
      Δs := fun θ x s => Δs N θ x s c
      hΔφ_smooth := contDiffOn_fix_c_4 hc_Uc hΔφ_cd hsub_s
      hΔs_smooth := contDiffOn_fix_c_4 hc_Uc hΔs_cd hsub_s
      hΔ_per := fun θ x s _ =>
        ⟨(hperΔφ θ x s c).1, (hperΔφ θ x s c).2, (hperΔs θ x s c).1, (hperΔs θ x s c).2⟩
      hΔ_lip := fun θ x₁ s₁' x₂ s₂' hs₁' hs₂' => by
        have ⟨h1, h2⟩ := hΔ_lip_rev (-θ) (-x₁) s₁' (-x₂) s₂' hs₁' hs₂'
        dsimp only [I, mkBandInputSys1Rev] at h1 h2
        rw [neg_neg, neg_neg, neg_neg] at h1 h2
        have habs : |-x₁ - -x₂| = |x₁ - x₂| := by rw [show -x₁ - -x₂ = -(x₁ - x₂) by ring, abs_neg]
        have habs1 : |-Δφ N θ x₁ s₁' c - -Δφ N θ x₂ s₂' c| = |Δφ N θ x₁ s₁' c - Δφ N θ x₂ s₂' c| := by
          rw [show -Δφ N θ x₁ s₁' c - -Δφ N θ x₂ s₂' c = -(Δφ N θ x₁ s₁' c - Δφ N θ x₂ s₂' c) by ring, abs_neg]
        rw [habs, habs1] at h1; rw [habs] at h2
        exact ⟨h1, h2⟩
      hΔs_bd := fun θ x s hs => by
        have h1 := hΔs_bd_rev (-θ) (-x) s hs
        rwa [neg_neg, neg_neg] at h1
      hpush_ode := fun hs hdx hds => hpush (hsub_s hs) hdx hds
      h := h
      hh_smooth := hh_rev_cd.comp contDiff_neg
      hh_per := fun u => by
        dsimp only [h]
        have h1 := hh_rev_per (-u - 1)
        rw [sub_add_cancel] at h1
        rw [neg_add, ← sub_eq_add_neg]; exact h1.symm
      hh_mem := fun u => hh_rev_mem (-u)
      hh_slice_mem := fun θ u hθ => by
        dsimp only [s_sol, h]
        rw [show -(2 * Real.pi * u) = 2 * Real.pi * (-u) by ring]
        exact hh_rev_slice (-θ) (-u) (by rwa [abs_neg])
      hh_inv := fun z => by
        obtain ⟨u, hu⟩ := hH_rev_surj (-z)
        have hHu : H (-u) = z := by dsimp only [H]; rw [neg_neg, hu, neg_neg]
        have ⟨hx, hs⟩ := hH_fwd_both (-u)
        rw [hHu] at hx hs
        rw [hx, mul_div_cancel_left₀ _ two_pi_ne_zero, hs]
      hφ_graph_mono := fun θ u hθ => by
        let g_rev : ℝ → ℝ := fun w =>
          x_rev (-θ) (2 * Real.pi * w) (h_rev w) +
            I.Δφ N (-θ) (x_rev (-θ) (2 * Real.pi * w) (h_rev w)) (s_rev (-θ) (2 * Real.pi * w) (h_rev w)) c
        have hpos : 0 < deriv g_rev (-u) := hφ_rev_mono (-θ) (-u) (by rwa [abs_neg])
        have hfun : (fun w => x_sol θ (2 * Real.pi * w) (h w) +
            Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c) =
            fun w => -g_rev (-w) := by
          funext w
          dsimp only [g_rev, x_sol, s_sol, h, I, mkBandInputSys1Rev]
          rw [neg_neg, show -(2 * Real.pi * w) = 2 * Real.pi * (-w) by ring]
          ring
        rw [hfun]
        have hdiff_rev : DifferentiableAt ℝ g_rev (-u) := by
          have hmem_s : h_rev (-u) ∈ Ioo s_lo s_hi :=
            ⟨by linarith [hs_lo_δ, hδ_s_nn, (hh_rev_mem (-u)).1], by linarith [hs_hi_δ, hδ_s_nn, (hh_rev_mem (-u)).2]⟩
          have h3_open : IsOpen {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi} :=
            (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
          -- Wait: `|θ| = 3π` is on the boundary, but `hφ_rev_mono (-θ) (-u)` ALREADY implies `deriv g_rev (-u) ≠ 0`, hence `DifferentiableAt ℝ g_rev (-u)`!
          by_contra hnd
          rw [deriv_zero_of_not_differentiableAt hnd] at hpos
          exact lt_irrefl 0 hpos
        have hd : HasDerivAt (fun w => -g_rev (-w)) (deriv g_rev (-u)) u := by
          have h1 : HasDerivAt (fun w => -g_rev (-w)) (-(deriv g_rev (-u) * -1)) u :=
            (hdiff_rev.hasDerivAt.comp u (hasDerivAt_neg u)).neg
          exact h1.congr_deriv (by ring)
        rw [hd.deriv]; exact hpos
      α := B.α N c
      M₀ := (N : ℝ) ^ 2
      hM₀ := by nlinarith
      hdioph := hdioph
      H := H
      hH_smooth := (hH_rev_cd.comp contDiff_neg).neg
      hH_equiv := fun u => by
        dsimp only [H]
        have h1 := hH_rev_equiv (-u - 1)
        rw [sub_add_cancel] at h1
        rw [neg_add, ← sub_eq_add_neg]; linarith
      hH_deriv_pos := fun u => by
        have h1 : HasDerivAt H (-(deriv H_rev (-u) * -1)) u :=
          ((hH_rev_cd.differentiable (by simp) (-u)).hasDerivAt.comp u (hasDerivAt_neg u)).neg
        have h2 : HasDerivAt H (deriv H_rev (-u)) u := h1.congr_deriv (by ring)
        rw [h2.deriv]; exact hH_rev_pos (-u)
      hH_conj := fun u => by
        rw [(hH_fwd_both u).1, mul_div_cancel_left₀ _ two_pi_ne_zero] }
  refine ⟨D, q, rfl, rfl, rfl, hq0, hq1, ?_, ?_⟩
  · intro u s hs
    have h1 := (hret_rev_contr (-u) s hs).1
    change s_rev (-( -(2 * Real.pi))) (-(2 * Real.pi * u)) s ∈ Icc s₁ s₂
    rw [neg_neg, show -(2 * Real.pi * u) = 2 * Real.pi * (-u) by ring]
    exact h1
  · intro u s hs
    have h1 := (hret_rev_contr (-u) s hs).2
    change |s_rev (-(-(2 * Real.pi))) (-(2 * Real.pi * u)) s -
      h_rev (-(-x_rev (-(-(2 * Real.pi))) (-(2 * Real.pi * u)) s / (2 * Real.pi)))| ≤ q * |s - h_rev (-u)|
    rw [neg_neg, show -(2 * Real.pi * u) = 2 * Real.pi * (-u) by ring,
      show -(-x_rev (2 * Real.pi) (2 * Real.pi * -u) s / (2 * Real.pi)) =
        x_rev (2 * Real.pi) (2 * Real.pi * -u) s / (2 * Real.pi) by ring]
    exact h1

/-! ### 4. Main Assembly Theorems (`theorem_1_1_a_proof` and `theorem_1_1_c_proof`) -/

/-- Norm bound for `collarMap1 θ φ r` whenever `|r| < 1/4`: all such points lie inside
`Metric.closedBall (0 : Euc 3) 4`. -/
private lemma collarMap1_mem_closedBall {θ φ r : ℝ} (hr : |r| < 1 / 4) :
    collarMap1 θ φ r ∈ Metric.closedBall (0 : Euc 3) 4 := by
  have ⟨h1r_lo, h1r_hi, hB_lo, hB_hi⟩ := collarMap1_pos_aux hr φ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖collarMap1 θ φ r‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [collarMap1, Fin.sum_univ_three, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    have hB_nn : 0 ≤ 3 + Real.sqrt (1 + r) * Real.cos φ := by linarith
    have h1r_nn : 0 ≤ 1 + r := by linarith
    calc (Real.sqrt (3 + Real.sqrt (1 + r) * Real.cos φ) * Real.cos θ) ^ 2 +
          (Real.sqrt (3 + Real.sqrt (1 + r) * Real.cos φ) * Real.sin θ) ^ 2 +
          (Real.sqrt (1 + r) * Real.sin φ) ^ 2
        = (Real.sqrt (3 + Real.sqrt (1 + r) * Real.cos φ)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          (Real.sqrt (1 + r)) ^ 2 * Real.sin φ ^ 2 := by ring
      _ = (3 + Real.sqrt (1 + r) * Real.cos φ) * 1 + (1 + r) * Real.sin φ ^ 2 := by
          rw [Real.sq_sqrt hB_nn, Real.cos_sq_add_sin_sq, Real.sq_sqrt h1r_nn]
      _ ≤ 5 + 5 / 4 * 1 := by
          have hsin2 : Real.sin φ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq φ, sq_nonneg (Real.cos φ)]
          nlinarith
      _ ≤ 4 ^ 2 := by norm_num
  nlinarith [norm_nonneg (collarMap1 θ φ r)]

/-- First-coordinate sphere cap bound for `hopfMap ψ φ r` whenever `|r| < 1/4`:
`(hopfMap ψ φ r).ofLp 0 ≤ 7/8`. -/
private lemma hopfMap_ofLp_zero_le_seven_eighths {ψ φ r : ℝ} (hr : |r| < 1 / 4) :
    (hopfMap ψ φ r).ofLp 0 ≤ 7 / 8 := by
  simp only [hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  have hr_hi : r < 1 / 4 := (abs_lt.mp hr).2
  have hsq : Real.sqrt ((1 + r) / 2) ≤ 7 / 8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith⟩
  calc Real.sqrt ((1 + r) / 2) * Real.cos ψ
      ≤ Real.sqrt ((1 + r) / 2) * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one ψ) (Real.sqrt_nonneg _)
    _ ≤ 7 / 8 := by linarith

/-- Complete proof of **Theorem 1.1(a)** (`thm:main`, Part 1). -/
theorem theorem_1_1_a_proof :
    ∃ (P : PolyVectorField 3), P.degLe 159 ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        IsNestedConvergingToriSeq T T_inf ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j →
          if Even n then IsAbsJNormallyAttracting P.eval (T n) j
          else IsAbsJNormallyAttracting (fun x => -P.eval x) (T n) j) := by
  -- Step 1: Extract both System 1 averaged packages (s₀ = 13/14 and s₀ = 1/14)
  obtain ⟨N₀₁, hN₀₁, Δφ₁, Δs₁, Bφ₁, Bs₁, Rφ₁, Rs₁, hsm₁, hck₁, hte₁, hpu₁⟩ :=
    system1_averaged_package (s₀ := 13 / 14) (Or.inl rfl)
  obtain ⟨N₀₂, hN₀₂, Δφ₂, Δs₂, Bφ₂, Bs₂, Rφ₂, Rs₂, hsm₂, hck₂, hte₂, hpu₂⟩ :=
    system1_averaged_package (s₀ := 1 / 14) (Or.inr rfl)
  let I1 : BandInput := mkBandInputSys1Pos N₀₁ hN₀₁ Δφ₁ Δs₁ Bφ₁ Bs₁ Rφ₁ Rs₁ hsm₁ hck₁ hte₁
  let I2 : BandInput := mkBandInputSys1Rev N₀₂ hN₀₂ Δφ₂ Δs₂ Bφ₂ Bs₂ Rφ₂ Rs₂ hsm₂ hck₂ hte₂
  obtain ⟨B1⟩ := abstract_band_assembly I1
  obtain ⟨B2⟩ := abstract_band_assembly I2
  -- Step 2: Pick one shared good parameter `c` and threshold `N_final` via `exists_good_param_pair`
  let δ_min : ℝ := min B1.δ₁ B2.δ₁
  have hδm_pos : 0 < δ_min := lt_min B1.hδ₁_pos B2.hδ₁_pos
  have hsub1 : Icc (c_star_alt - δ_min) (c_star_alt + δ_min) ⊆ Icc (I1.c₀ - B1.δ₁) (I1.c₀ + B1.δ₁) :=
    fun c hc => ⟨by dsimp only [I1, mkBandInputSys1Pos]; linarith [hc.1, min_le_left B1.δ₁ B2.δ₁],
      by dsimp only [I1, mkBandInputSys1Pos]; linarith [hc.2, min_le_left B1.δ₁ B2.δ₁]⟩
  have hsub2 : Icc (c_star_alt - δ_min) (c_star_alt + δ_min) ⊆ Icc (I2.c₀ - B2.δ₁) (I2.c₀ + B2.δ₁) :=
    fun c hc => ⟨by dsimp only [I2, mkBandInputSys1Rev]; linarith [hc.1, min_le_right B1.δ₁ B2.δ₁],
      by dsimp only [I2, mkBandInputSys1Rev]; linarith [hc.2, min_le_right B1.δ₁ B2.δ₁]⟩
  let N_start : ℕ := max B1.N_band B2.N_band
  have hNs_ge1 : 1 ≤ N_start := by
    have : 20 ≤ B1.N_band := le_trans (le_max_right _ _) B1.hN_band_ge
    omega
  let l_min : ℝ := min B1.l B2.l
  let u_max : ℝ := max B1.u B2.u
  let Cerr_max : ℝ := max B1.C_err B2.C_err
  let Clip_max : ℝ := max B1.C_lip B2.C_lip
  obtain ⟨c, hc_mem, N_good, hgood⟩ := exists_good_param_pair
    (c₁ := c_star_alt - δ_min) (c₂ := c_star_alt + δ_min) (by linarith)
    (N₀ := N_start) hNs_ge1
    (α₁ := B1.α) (β₁ := B1.β) (α₂ := B2.α) (β₂ := B2.β)
    (l := l_min) (u := u_max) (C_err := Cerr_max) (C_lip := Clip_max)
    (lt_min B1.hl_pos B2.hl_pos) (le_trans B1.hu_nn (le_max_left _ _))
    (le_trans B1.hCerr_nn (le_max_left _ _)) (le_trans B1.hClip_nn (le_max_left _ _))
    (fun N hN => (B1.hα_cont N (le_trans (le_max_left _ _) hN)).mono hsub1)
    (fun N hN c₁ hc₁ c₂ hc₂ =>
      let h := B1.hβ_lip N (le_trans (le_max_left _ _) hN) c₁ (hsub1 hc₁) c₂ (hsub1 hc₂)
      ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)) h.1,
       le_trans h.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩)
    (fun N hN c' hc' =>
      le_trans (B1.hαβ N (le_trans (le_max_left _ _) hN) c' (hsub1 hc'))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ)))))
    (fun N hN c' hc' hd c'' hc'' =>
      le_trans (B1.hα_lip N (le_trans (le_max_left _ _) hN) c' (hsub1 hc') hd c'' (hsub1 hc''))
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ))))) (abs_nonneg _)))
    (fun N hN => (B2.hα_cont N (le_trans (le_max_right _ _) hN)).mono hsub2)
    (fun N hN c₁ hc₁ c₂ hc₂ =>
      let h := B2.hβ_lip N (le_trans (le_max_right _ _) hN) c₁ (hsub2 hc₁) c₂ (hsub2 hc₂)
      ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)) h.1,
       le_trans h.2 (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩)
    (fun N hN c' hc' =>
      le_trans (B2.hαβ N (le_trans (le_max_right _ _) hN) c' (hsub2 hc'))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ)))))
    (fun N hN c' hc' hd c'' hc'' =>
      le_trans (B2.hα_lip N (le_trans (le_max_right _ _) hN) c' (hsub2 hc') hd c'' (hsub2 hc''))
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (-(2 : ℝ))))) (abs_nonneg _)))
  let N_final : ℕ := max N_start N_good
  have hδm_le : δ_min ≤ radQ (1 / 168) 8 / 4 / 4 := le_trans (min_le_left _ _) B1.hδ₁_le
  have hc_Uc : c ∈ Ioo (c_star_alt - radQ (1 / 168) 8 / 4) (c_star_alt + radQ (1 / 168) 8 / 4) :=
    ⟨by linarith [hc_mem.1, hδm_le, delta_sys_bounds.1],
     by linarith [hc_mem.2, hδm_le, delta_sys_bounds.1]⟩
  -- Step 3: Build even (attracting, `s₀ = 13/14`) and odd (repelling, `s₀ = 1/14`) `SuspensionData`
  have hD_even : ∀ k : ℕ, ∃ (D : SuspensionData (collarChart1 c)) (q : ℝ),
      D.N = N_final + k ∧
      D.s_lo = (13 / 14 : ℝ) - radQ (1 / 168) 8 / 8 ∧
      D.s_hi = (13 / 14 : ℝ) + radQ (1 / 168) 8 / 8 ∧
      0 < q ∧ q < 1 ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂) ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → |D.S_ret u s - D.h (D.X_ret u s)| ≤ q * |s - D.h u|) := by
    intro k
    have hNk_B1 : B1.N_band ≤ N_final + k := by omega
    have hNk_N0 : N₀₁ ≤ N_final + k := le_trans (le_trans (le_max_left _ _) B1.hN_band_ge) hNk_B1
    have hdioph_k : IsDioph1D (((N_final + k : ℕ) : ℝ) ^ 2) (B1.α (N_final + k) c) :=
      (hgood (N_final + k) (by omega)).1
    obtain ⟨D, q, hN_eq, hslo, hshi, hq0, hq1, hret, hcontr⟩ :=
      exists_suspension_of_fwd_band I1 B1 (collarChart1 c) (N_final + k) hNk_B1 c (hsub1 hc_mem) hdioph_k
        (fun hs hdx hds => by
          have ⟨_, _, hφ, hr⟩ := hpu₁ (N_final + k) hNk_N0 c hc_Uc hs hdx hds
          exact ⟨by simpa only [one_div, collarChart1, I1, mkBandInputSys1Pos] using hφ,
            by simpa only [one_div, collarChart1, I1, mkBandInputSys1Pos] using hr⟩)
    refine ⟨D, q, hN_eq, ?_, ?_, hq0, hq1, hret, hcontr⟩
    · rw [hslo]; dsimp only [I1, mkBandInputSys1Pos]; ring
    · rw [hshi]; dsimp only [I1, mkBandInputSys1Pos]; ring
  have hD_odd : ∀ k : ℕ, ∃ (D : SuspensionData (collarChart1 c)) (q : ℝ),
      D.N = N_final + k + 1 ∧
      D.s_lo = (1 / 14 : ℝ) - radQ (1 / 168) 8 / 8 ∧
      D.s_hi = (1 / 14 : ℝ) + radQ (1 / 168) 8 / 8 ∧
      0 < q ∧ q < 1 ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_bwd u s ∈ Icc D.s₁ D.s₂) ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → |D.S_bwd u s - D.h (D.X_bwd u s)| ≤ q * |s - D.h u|) := by
    intro k
    have hNk_B2 : B2.N_band ≤ N_final + k + 1 := by omega
    have hNk_N0 : N₀₂ ≤ N_final + k + 1 := le_trans (le_trans (le_max_left _ _) B2.hN_band_ge) hNk_B2
    have hdioph_k : IsDioph1D (((N_final + k + 1 : ℕ) : ℝ) ^ 2) (B2.α (N_final + k + 1) c) :=
      (hgood (N_final + k + 1) (by omega)).2
    exact exists_suspension_of_rev_sys1_band N₀₂ hN₀₂ Δφ₂ Δs₂ Bφ₂ Bs₂ Rφ₂ Rs₂ hsm₂ hck₂ hte₂
      B2 (N_final + k + 1) hNk_B2 c (hsub2 hc_mem) hdioph_k
      (fun hs hdx hds => by
        have ⟨_, _, hφ, hr⟩ := hpu₂ (N_final + k + 1) hNk_N0 c hc_Uc hs hdx hds
        exact ⟨by simpa only [one_div, collarChart1] using hφ,
          by simpa only [one_div, collarChart1] using hr⟩)
  choose D_even q_even hDe_N hDe_lo hDe_hi hqe0 hqe1 hDe_ret hDe_contr using hD_even
  choose D_odd q_odd hDo_N hDo_lo hDo_hi hqo0 hqo1 hDo_ret hDo_contr using hD_odd
  -- Interleave even and odd tori into a single sequence `D_seq : ℕ → SuspensionData (collarChart1 c)`
  let D_seq : ℕ → SuspensionData (collarChart1 c) := fun n =>
    if Even n then D_even (n / 2) else D_odd (n / 2)
  let R_seq : ℕ → ℝ × ℝ → ℝ := fun n => (D_seq n).collarGraphR
  let T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ := fun n => (D_seq n).collarTorus
  have hδ8_lt : radQ (1 / 168) 8 / 8 < 1 / 200 := by linarith [delta_sys_bounds.2]
  have hδ8_pos : 0 < radQ (1 / 168) 8 / 8 := by linarith [delta_sys_bounds.1]
  have hNf_ge20 : 20 ≤ N_final := by
    have : 20 ≤ B1.N_band := le_trans (le_max_right _ _) B1.hN_band_ge
    omega
  -- Verify radial bounds and strict nesting `R_seq (n + 1) < R_seq n`
  have hR_pos : ∀ n θ φ, 0 < R_seq n (θ, φ) := fun n θ φ => ((D_seq n).collarGraphR_bounds θ φ).2.2.1
  have hR_lt : ∀ n θ φ, R_seq n (θ, φ) < 1 / 8 := by
    intro n θ φ
    have hbd := ((D_seq n).collarGraphR_bounds θ φ).2.1
    have hden : (8 : ℝ) < 2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo := by
      dsimp only [D_seq]
      split_ifs
      · rw [hDe_N, hDe_lo]
        have : (20 : ℝ) ≤ ((N_final + n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N_final + n / 2 by omega)
        linarith
      · rw [hDo_N, hDo_lo]
        have : (20 : ℝ) ≤ ((N_final + n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 20 ≤ N_final + n / 2 + 1 by omega)
        linarith
    exact lt_trans hbd ((one_div_lt_one_div (D_seq n).h2N_pos (by norm_num : (0 : ℝ) < 8)).mpr hden)
  have hR_nested : ∀ n θ₁ φ₁ θ₂ φ₂, R_seq (n + 1) (θ₁, φ₁) < R_seq n (θ₂, φ₂) := by
    intro n θ₁ φ₁ θ₂ φ₂
    have hhi1 := ((D_seq (n + 1)).collarGraphR_bounds θ₁ φ₁).2.1
    have hlo0 := ((D_seq n).collarGraphR_bounds θ₂ φ₂).1
    have hden_lt : 2 * ((D_seq n).N : ℝ) + (D_seq n).s_hi < 2 * ((D_seq (n + 1)).N : ℝ) + (D_seq (n + 1)).s_lo := by
      by_cases he : Even n
      · have hne : ¬Even (n + 1) := by rwa [Nat.even_add_one, not_not]
        have hdiv : (n + 1) / 2 = n / 2 := by
          rcases he with ⟨k, rfl⟩; omega
        dsimp only [D_seq]
        rw [if_pos he, if_neg hne, hdiv, hDe_N, hDe_hi, hDo_N, hDo_lo]
        push_cast; linarith
      · have he1 : Even (n + 1) := by rwa [Nat.even_add_one]
        have hdiv : (n + 1) / 2 = n / 2 + 1 := by
          have ho : Odd n := Nat.not_even_iff_odd.mp he
          rcases ho with ⟨k, rfl⟩; omega
        dsimp only [D_seq]
        rw [if_neg he, if_pos he1, hdiv, hDo_N, hDo_hi, hDe_N, hDe_lo]
        push_cast; linarith
    have hpos0 : 0 < 2 * ((D_seq n).N : ℝ) + (D_seq n).s_hi := by
      linarith [(D_seq n).h2N_pos, (D_seq n).hs_lo_lt, (D_seq n).hs₁_lt, (D_seq n).hs₂_lt]
    exact lt_trans hhi1 (lt_trans ((one_div_lt_one_div (D_seq (n + 1)).h2N_pos hpos0).mpr hden_lt) hlo0)
  have hR_zero : ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ θ φ, R_seq n (θ, φ) < ε := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨2 * M₀, fun n hn θ φ => ?_⟩
    have hbd := ((D_seq n).collarGraphR_bounds θ φ).2.1
    have hden : 1 / ε < 2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo := by
      have hM_le : (M₀ : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (show M₀ ≤ n / 2 by omega)
      dsimp only [D_seq]
      split_ifs
      · rw [hDe_N, hDe_lo]; push_cast; linarith
      · rw [hDo_N, hDo_lo]; push_cast; linarith
    have hinv : 1 / (2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo) < ε := by
      rw [div_lt_iff₀ (D_seq n).h2N_pos]
      have := (div_lt_iff₀ hε).mp hden
      linarith
    exact lt_trans hbd hinv
  -- Assemble all conclusions for `polyField3D c`!
  refine ⟨polyField3D c, polyField3D_degLe c, T, limitTorus1, Metric.closedBall (0 : Euc 3) 4,
    isCompact_closedBall _ _, ?_, ?_, limitTorus1_invariant c, ?_, ?_, ?_, ?_⟩
  · -- `limitTorus1.carrier ⊆ closedBall 0 4`
    rintro _ ⟨v, rfl⟩
    exact collarMap1_mem_closedBall (by norm_num : |(0 : ℝ)| < 1 / 4)
  · -- `(T n).carrier ⊆ closedBall 0 4`
    intro n _ ⟨v, hv⟩
    rw [← hv]
    have hbd := (D_seq n).collarGraphR_bounds (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
    exact collarMap1_mem_closedBall (abs_lt.mpr ⟨by linarith [hbd.2.2.1], hbd.2.2.2⟩)
  · -- `IsNestedConvergingToriSeq T limitTorus1`
    exact collarTorus1_isNestedConvergingToriSeq R_seq
      (fun n => (D_seq n).collarGraphR_smooth)
      (fun n => (D_seq n).collarGraphR_periodic)
      hR_pos hR_lt hR_nested hR_zero
  · -- `∀ n, IsLocallyMaximal (polyField3D c).eval Set.univ (T n).carrier`
    intro n
    dsimp only [T, D_seq]
    split_ifs with he
    · exact (D_even (n / 2)).collarTorus_isLocallyMaximal_of_fwd (hqe0 _) (hqe1 _) (hDe_contr _)
    · exact (D_odd (n / 2)).collarTorus_isLocallyMaximal_of_bwd (hqo0 _) (hqo1 _) (hDo_contr _)
  · -- `∀ n, SmoothlyConjToDiophantineFlow (polyField3D c).eval (T n)`
    intro n
    exact (D_seq n).collarTorus_smoothlyConjToDiophantineFlow
  · -- Alternating `IsAbsJNormallyAttracting` for all `j ≥ 1`
    intro n j hj
    dsimp only [T, D_seq]
    split_ifs with he
    · exact (D_even (n / 2)).collarTorus_isAbsJNormallyAttracting_all_of_fwd
        (hqe0 _) (hqe1 _) (hDe_ret _) (hDe_contr _) j hj
    · exact (D_odd (n / 2)).collarTorus_isAbsJNormallyAttracting_neg_all_of_bwd
        (hqo0 _) (hqo1 _) (hDo_ret _) (hDo_contr _) j hj

/-- Complete proof of **Theorem 1.1(c)** (`thm:main`, Part 3): both the `ℝ³` and `S³` halves. -/
theorem theorem_1_1_c_proof :
    (∃ (P : PolyVectorField 3), NowhereZeroOn P.eval Set.univ ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier) atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j)) ∧
    (∃ (Q : PolyVectorField 4), TangentToSphere Q.eval ∧ NowhereZeroOn Q.eval (unitSphere 4) ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4))
        (T_inf : EmbeddedTorus ∞ 2 4 (unitSphere 4)),
        IsInvariantSet Q.eval (unitSphere 4) T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier) atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow Q.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting Q.eval (T n) j)) := by
  obtain ⟨N₀, hN₀, Δφ, Δs, Bφ, Bs, Rφ, Rs, hsm, hck, hte, hpu⟩ := system2_averaged_package
  let I3 : BandInput := mkBandInputSys2 N₀ hN₀ Δφ Δs Bφ Bs Rφ Rs hsm hck hte
  obtain ⟨B3⟩ := abstract_band_assembly I3
  have hN3_ge1 : 1 ≤ B3.N_band := by
    have : 20 ≤ B3.N_band := le_trans (le_max_right _ _) B3.hN_band_ge
    omega
  -- Reuse `exists_good_param_pair` with the same band twice to pick one good `c` and `N_good`!
  obtain ⟨c, hc_mem, N_good, hgood⟩ := exists_good_param_pair
    (c₁ := c_star_cot - B3.δ₁) (c₂ := c_star_cot + B3.δ₁) (by linarith [B3.hδ₁_pos])
    (N₀ := B3.N_band) hN3_ge1
    (α₁ := B3.α) (β₁ := B3.β) (α₂ := B3.α) (β₂ := B3.β)
    (l := B3.l) (u := B3.u) (C_err := B3.C_err) (C_lip := B3.C_lip)
    B3.hl_pos B3.hu_nn B3.hCerr_nn B3.hClip_nn
    B3.hα_cont B3.hβ_lip B3.hαβ B3.hα_lip
    B3.hα_cont B3.hβ_lip B3.hαβ B3.hα_lip
  let N_final : ℕ := max B3.N_band N_good
  have hδ₁_le3 : B3.δ₁ ≤ radQ (1 / 168) 8 / 4 / 4 := B3.hδ₁_le
  have hc_Uc : c ∈ Ioo (c_star_cot - radQ (1 / 168) 8 / 4) (c_star_cot + radQ (1 / 168) 8 / 4) :=
    ⟨by linarith [hc_mem.1, hδ₁_le3, delta_sys_bounds.1],
     by linarith [hc_mem.2, hδ₁_le3, delta_sys_bounds.1]⟩
  have hD : ∀ n : ℕ, ∃ (D : SuspensionData (collarChart2 c)) (q : ℝ),
      D.N = N_final + n ∧
      D.s_lo = (13 / 14 : ℝ) - radQ (1 / 168) 8 / 8 ∧
      D.s_hi = (13 / 14 : ℝ) + radQ (1 / 168) 8 / 8 ∧
      0 < q ∧ q < 1 ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → D.S_ret u s ∈ Icc D.s₁ D.s₂) ∧
      (∀ u s, s ∈ Icc D.s₁ D.s₂ → |D.S_ret u s - D.h (D.X_ret u s)| ≤ q * |s - D.h u|) := by
    intro n
    have hNn_B3 : B3.N_band ≤ N_final + n := by omega
    have hNn_N0 : N₀ ≤ N_final + n := le_trans (le_trans (le_max_left _ _) B3.hN_band_ge) hNn_B3
    have hdioph_n : IsDioph1D (((N_final + n : ℕ) : ℝ) ^ 2) (B3.α (N_final + n) c) :=
      (hgood (N_final + n) (by omega)).1
    obtain ⟨D, q, hN_eq, hslo, hshi, hq0, hq1, hret, hcontr⟩ :=
      exists_suspension_of_fwd_band I3 B3 (collarChart2 c) (N_final + n) hNn_B3 c hc_mem hdioph_n
        (fun hs hdx hds => by
          have ⟨_, _, hφ, hr⟩ := hpu (N_final + n) hNn_N0 c hc_Uc hs hdx hds
          exact ⟨by simpa only [one_div, collarChart2, I3, mkBandInputSys2] using hφ,
            by simpa only [one_div, collarChart2, I3, mkBandInputSys2] using hr⟩)
    refine ⟨D, q, hN_eq, ?_, ?_, hq0, hq1, hret, hcontr⟩
    · rw [hslo]; dsimp only [I3, mkBandInputSys2]; ring
    · rw [hshi]; dsimp only [I3, mkBandInputSys2]; ring
  choose D_seq q_seq hD_N hD_lo hD_hi hq0 hq1 hD_ret hD_contr using hD
  let R_seq : ℕ → ℝ × ℝ → ℝ := fun n => (D_seq n).collarGraphR
  let T_seq : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4) := fun n => (D_seq n).collarTorus
  have hδ8_lt : radQ (1 / 168) 8 / 8 < 1 / 200 := by linarith [delta_sys_bounds.2]
  have hR_bd : ∀ n θ φ, 0 < R_seq n (θ, φ) ∧ R_seq n (θ, φ) < 1 / 4 :=
    fun n θ φ => ⟨((D_seq n).collarGraphR_bounds θ φ).2.2.1, ((D_seq n).collarGraphR_bounds θ φ).2.2.2⟩
  have hR_zero : ∀ ε > 0, ∃ M, ∀ n ≥ M, ∀ θ φ, R_seq n (θ, φ) < ε := by
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨M₀, fun n hn θ φ => ?_⟩
    have hbd := ((D_seq n).collarGraphR_bounds θ φ).2.1
    have hM_le : (M₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hden : 1 / ε < 2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo := by
      rw [hD_N, hD_lo]; push_cast; linarith
    have hinv : 1 / (2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo) < ε := by
      rw [div_lt_iff₀ (D_seq n).h2N_pos]
      have := (div_lt_iff₀ hε).mp hden
      linarith
    exact lt_trans hbd hinv
  have hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (T_seq m).carrier (T_seq n).carrier := by
    have hlt_disj : ∀ {m n : ℕ}, m < n → Disjoint (T_seq m).carrier (T_seq n).carrier := by
      intro m n hmn
      rw [Set.disjoint_left]
      rintro p ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
      have h1 := hopfMap_hrVal (ψ := mobiusPsi (2 * Real.pi * v₁.ofLp 0) (R_seq m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)))
        (φ := 2 * Real.pi * v₁.ofLp 1)
        (r := R_seq m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1))
        (abs_lt.mpr ⟨by linarith [(hR_bd m (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)).1],
          by linarith [(hR_bd m (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)).2]⟩)
      have h2 := hopfMap_hrVal (ψ := mobiusPsi (2 * Real.pi * v₂.ofLp 0) (R_seq n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1)))
        (φ := 2 * Real.pi * v₂.ofLp 1)
        (r := R_seq n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1))
        (abs_lt.mpr ⟨by linarith [(hR_bd n (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)).1],
          by linarith [(hR_bd n (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)).2]⟩)
      have hreq : R_seq m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1) =
          R_seq n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1) := by
        rw [← h1, ← h2]
        exact congrArg (fun q : Euc 4 => hrVal (q.ofLp 0) (q.ofLp 1)) hv₂.symm
      have hlo_m := ((D_seq m).collarGraphR_bounds (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)).1
      have hhi_n := ((D_seq n).collarGraphR_bounds (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)).2.1
      have hden_lt : 2 * ((D_seq m).N : ℝ) + (D_seq m).s_hi < 2 * ((D_seq n).N : ℝ) + (D_seq n).s_lo := by
        rw [hD_N m, hD_hi m, hD_N n, hD_lo n]
        have hmn_r : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
        push_cast at hmn_r ⊢; linarith
      have hpos_m : 0 < 2 * ((D_seq m).N : ℝ) + (D_seq m).s_hi := by
        linarith [(D_seq m).h2N_pos, (D_seq m).hs_lo_lt, (D_seq m).hs₁_lt, (D_seq m).hs₂_lt]
      have hlt := lt_trans hhi_n (lt_trans ((one_div_lt_one_div (D_seq n).h2N_pos hpos_m).mpr hden_lt) hlo_m)
      linarith
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hdist : Tendsto (fun n => Metric.hausdorffDist (T_seq n).carrier limitTorus2.carrier) atTop (nhds 0) :=
    (collarTorus2_hausdorff_tendsto R_seq
      (fun n => (D_seq n).collarGraphR_smooth)
      (fun n => (D_seq n).collarGraphR_periodic)
      hR_bd hR_zero).2
  have hconj : ∀ n : ℕ, SmoothlyConjToDiophantineFlow (hopfPolyField c).eval (T_seq n) :=
    fun n => (D_seq n).collarTorus_smoothlyConjToDiophantineFlow
  have hnhi : ∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (hopfPolyField c).eval (T_seq n) j :=
    fun n j hj => (D_seq n).collarTorus_isAbsJNormallyAttracting_all_of_fwd
      (hq0 n) (hq1 n) (hD_ret n) (hD_contr n) j hj
  have hseq_cap : ∀ n θ, ((T_seq n).param θ).ofLp 0 ≤ 7 / 8 := fun n θ => by
    have hbd := hR_bd n (2 * Real.pi * θ.ofLp 0) (2 * Real.pi * θ.ofLp 1)
    exact hopfMap_ofLp_zero_le_seven_eighths (abs_lt.mpr ⟨by linarith [hbd.1], hbd.2⟩)
  have hinf_cap : ∀ θ, (limitTorus2.param θ).ofLp 0 ≤ 7 / 8 := fun θ =>
    hopfMap_ofLp_zero_le_seven_eighths (by norm_num : |(0 : ℝ)| < 1 / 4)
  refine ⟨theorem_1_1_c_R3_of_S3 c T_seq limitTorus2 hseq_cap hinf_cap
      (limitTorus2_invariant c) hdisj hdist hconj hnhi,
    hopfPolyField c, hopfPolyField_tangent c, hopfPolyField_nowhereZero c,
    T_seq, limitTorus2, limitTorus2_invariant c, hdisj, hdist, hconj, hnhi⟩

end AttractingTori.Proofs.MainAssembly
