-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.BandFlow
public import AttractingTori.Proofs.AveragingBridge
public import AttractingTori.Proofs.SystemInstantiations
public import AttractingTori.Proofs.ReturnODE
public import AttractingTori.Proofs.ParameterTuning
public import AttractingTori.Proofs.CircleKAM
public import AttractingTori.Proofs.CircleKAM2
public import AttractingTori.Proofs.GraphTransform
public import AttractingTori.Proofs.GraphTransformUpgrade
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.BandAssembly

open scoped ContDiff Topology
open Set Metric Filter
open AttractingTori.Proofs.BandFlow
open AttractingTori.Proofs.AveragingBridge
open AttractingTori.Proofs.SystemInstantiations
open AttractingTori.Proofs.ReturnODE
open AttractingTori.Proofs.ParameterTuning
open AttractingTori.Proofs.CircleKAM
open AttractingTori.Proofs.CircleKAM2
open AttractingTori.Proofs.GraphTransform
open AttractingTori.Proofs.GraphTransformUpgrade

/-!
# Unified Single-Band Assembly (`AveragingBridge` + `ReturnODE` + `ParameterTuning` + `BandFlow`)

Takes a `BandInput` (matching `system1_averaged_package`, time-and-angle-reversed
`system1_averaged_package` at `1/14`, or `system2_averaged_package`) and produces:
1. A parameter interval `[c₀ - δ₁, c₀ + δ₁]`, threshold `N_band`, rotation numbers `α N c`, and
   bi-Lipschitz leading approximations `β N c` satisfying all four hypotheses of
   `CircleKAM2.exists_good_param_ae` / `exists_good_param_pair`.
2. For every `N ≥ N_band` and `c ∈ [c₀ - δ₁, c₀ + δ₁]` with `IsDioph1D (N^2) (α N c)`, the
   complete `C^∞` invariant graph `h`, `C^∞` Diophantine circle conjugacy `H`, `2π`-return strip
   contraction `q < 1`, and jointly `C^∞` `|θ| ≤ 3π` ODE flow `(x_sol, s_sol)` ready for
   `CollarSuspension.SuspensionData`.
-/

/-- Scaling parameter `η_N = ((2N)⁻¹)^13`. -/
noncomputable def etaN (N : ℕ) : ℝ := ((2 * (N : ℝ))⁻¹) ^ 13

lemma etaN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < etaN N := by
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold etaN; positivity

lemma muN_pos {N : ℕ} (hN : 1 ≤ N) : 0 < muN N := by
  have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold muN; positivity

lemma rho_le_inv_twoN {N : ℕ} (hN : 1 ≤ N) : (2 * (N : ℝ))⁻¹ ≤ 1 / 2 := by
  have h1 : (2 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  rw [one_div]
  exact inv_anti₀ (by norm_num) h1

lemma etaN_le_one {N : ℕ} (hN : 1 ≤ N) : etaN N ≤ 1 := by
  unfold etaN
  exact pow_le_one₀ (by positivity) ((rho_le_inv_twoN hN).trans (by norm_num))

lemma muN_le_etaN_sq {N : ℕ} (hN : 1 ≤ N) : muN N ≤ (etaN N) ^ 2 := by
  unfold muN etaN
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) ((rho_le_inv_twoN hN).trans (by norm_num)) (by omega)

lemma muN_le_etaN {N : ℕ} (hN : 1 ≤ N) : muN N ≤ etaN N :=
  (muN_le_etaN_sq hN).trans (by nlinarith [etaN_pos hN, etaN_le_one hN])

lemma etaN_pow7_le_muN_pow3 {N : ℕ} (hN : 1 ≤ N) : (etaN N) ^ 7 ≤ (muN N) ^ 3 := by
  unfold muN etaN
  rw [← pow_mul, ← pow_mul]
  exact pow_le_pow_of_le_one (by positivity) ((rho_le_inv_twoN hN).trans (by norm_num)) (by omega)

lemma muN_le_Nsq_rpow_neg11 {N : ℕ} (hN : 1 ≤ N) :
    muN N ≤ ((N : ℝ) ^ 2) ^ (-11 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold muN
  have h1 : (2 * (N : ℝ))⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos (by linarith)
  have h2 : ((2 * (N : ℝ))⁻¹) ^ 30 ≤ ((N : ℝ)⁻¹) ^ 30 := pow_le_pow_left₀ (by positivity) h1 30
  have h3 : ((N : ℝ)⁻¹) ^ 30 ≤ ((N : ℝ)⁻¹) ^ 22 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN_ge1) (by omega)
  have h4 : ((N : ℝ)⁻¹) ^ 22 = ((N : ℝ) ^ 2) ^ (-11 : ℝ) := by
    rw [Real.rpow_neg (sq_nonneg _), show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← pow_mul, inv_pow]
  linarith

lemma muN_sq_le_N_rpow_neg2 {N : ℕ} (hN : 1 ≤ N) :
    (muN N) ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  unfold muN
  rw [← pow_mul]
  have h1 : (2 * (N : ℝ))⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos (by linarith)
  have h2 : ((2 * (N : ℝ))⁻¹) ^ 60 ≤ ((N : ℝ)⁻¹) ^ 60 := pow_le_pow_left₀ (by positivity) h1 60
  have h3 : ((N : ℝ)⁻¹) ^ 60 ≤ ((N : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN_ge1) (by omega)
  have h4 : ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hN_pos.le, Real.rpow_two, inv_pow]
  linarith

lemma tendsto_etaN : Tendsto etaN atTop (nhds 0) := by
  unfold etaN
  have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ))⁻¹) atTop (nhds 0) := by
    refine Tendsto.inv_tendsto_atTop ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two
  simpa [zero_pow (by norm_num : 13 ≠ 0)] using h1.pow 13

lemma tendsto_muN : Tendsto muN atTop (nhds 0) :=
  squeeze_zero (fun N => (by unfold muN; positivity))
    (fun N => by
      by_cases hN : 1 ≤ N
      · exact muN_le_etaN hN
      · have h0 : N = 0 := by omega
        subst h0; simp [muN, etaN])
    tendsto_etaN

/-- Input package for a single attracting band (covering System 1 `13/14`, reversed System 1 `1/14`,
and System 2 `13/14`). -/
structure BandInput where
  s₀ : ℝ
  c₀ : ℝ
  δ : ℝ
  hδ : 0 < δ
  hs₀_lo : 0 < s₀ - δ
  hs₀_hi : s₀ + δ < 1
  F_lim : ℝ → ℝ → ℝ
  hFlim_cd : ContDiffOn ℝ ∞ (Function.uncurry F_lim)
    (Ioo (c₀ - δ) (c₀ + δ) ×ˢ Ioo (s₀ - δ) (s₀ + δ))
  hFlim_zero : F_lim c₀ s₀ = 0
  hFlim_ds_neg : deriv (F_lim c₀) s₀ < 0
  a_c : ℝ
  ha_c_ne : a_c ≠ 0
  hFlim_dc : ∀ c ∈ Ioo (c₀ - δ) (c₀ + δ), ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
    HasDerivAt (fun c' => F_lim c' s) a_c c
  N₀ : ℕ
  hN₀ : 20 ≤ N₀
  Δφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  Δs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  Bφ : ℕ → ℝ → ℝ → ℝ
  Bs : ℕ → ℝ → ℝ → ℝ
  Rφ : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  Rs : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  hsmooth_per : ∀ N ≥ N₀,
    let U_s := Ioo (s₀ - δ) (s₀ + δ)
    let U_c := Ioo (c₀ - δ) (c₀ + δ)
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
    (∀ θ x s c, Rs N (θ + 2 * Real.pi) x s c = Rs N θ x s c ∧ Rs N θ (x + 2 * Real.pi) s c = Rs N θ x s c)
  hck_bounds : ∀ k : ℕ, ∃ C_k : ℝ, 0 ≤ C_k ∧ ∀ N ≥ N₀,
    (∀ p : EuclideanSpace ℝ (Fin 2), p.ofLp 0 ∈ Ioo (s₀ - δ) (s₀ + δ) → p.ofLp 1 ∈ Ioo (c₀ - δ) (c₀ + δ) →
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bφ N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * (etaN N) ^ 2 ∧
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 2) => Bs N (q.ofLp 0) (q.ofLp 1)) p‖ ≤ C_k * muN N) ∧
    (∀ (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)), p.ofLp 1 ∈ Ioo (s₀ - δ) (s₀ + δ) → p.ofLp 2 ∈ Ioo (c₀ - δ) (c₀ + δ) →
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Δs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * etaN N ∧
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rφ N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7 ∧
      ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => Rs N θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) p‖ ≤ C_k * (etaN N) ^ 7)
  htend_Bs : ∀ k l : ℕ, TendstoUniformlyOn
    (fun (N : ℕ) (p : ℝ × ℝ) =>
      iteratedDeriv l (fun c => iteratedDeriv k (fun s => 2 * Real.pi * Bs N s c / muN N) p.1) p.2)
    (fun p : ℝ × ℝ =>
      iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_lim c s) p.1) p.2)
    atTop (Ioo (s₀ - δ) (s₀ + δ) ×ˢ Ioo (c₀ - δ) (c₀ + δ))

/-! ### Helper 1: Convert `BandInput` Bounds from `EuclideanSpace` to `Prod` -/

lemma BandInput.prod_smooth_and_bounds (I : BandInput) (K : ℕ) :
    ∃ (C_B C_R C_Δ : ℝ), 1 ≤ C_B ∧ 0 ≤ C_R ∧ 0 ≤ C_Δ ∧
      ∀ N ≥ I.N₀,
        let U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
        let U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
        ContDiffOn ℝ ∞ (Function.uncurry (I.Bφ N)) (U_s ×ˢ U_c) ∧
        ContDiffOn ℝ ∞ (Function.uncurry (I.Bs N)) (U_s ×ˢ U_c) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Δφ N p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Δs N p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Rφ N p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Rs N p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
        (∀ k ≤ K, ∀ p ∈ U_s ×ˢ U_c,
          ‖iteratedFDeriv ℝ k (Function.uncurry (I.Bφ N)) p‖ ≤ C_B * (etaN N) ^ 2 ∧
          ‖iteratedFDeriv ℝ k (Function.uncurry (I.Bs N)) p‖ ≤ C_B * muN N) ∧
        (∀ θ : ℝ, ∀ k ≤ K, ∀ p ∈ Set.univ ×ˢ (U_s ×ˢ U_c),
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Δφ N θ q.1 q.2.1 q.2.2) p‖ ≤ C_Δ * etaN N ∧
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Δs N θ q.1 q.2.1 q.2.2) p‖ ≤ C_Δ * etaN N ∧
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Rφ N θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * (etaN N) ^ 7 ∧
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Rs N θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * (etaN N) ^ 7) := by
  classical
  let C_raw : ℕ → ℝ := fun k => (I.hck_bounds k).choose
  have hC_nn : ∀ k, 0 ≤ C_raw k := fun k => (I.hck_bounds k).choose_spec.1
  have hC_bd : ∀ k, ∀ N ≥ I.N₀, _ := fun k => (I.hck_bounds k).choose_spec.2
  let M : ℝ := (∑ k ∈ Finset.range (K + 1), C_raw k * (2 : ℝ) ^ k) + 1
  have hM_ge1 : 1 ≤ M := by
    have : 0 ≤ ∑ k ∈ Finset.range (K + 1), C_raw k * (2 : ℝ) ^ k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hC_nn k) (by positivity)
    linarith
  refine ⟨M, M, M, hM_ge1, by linarith, by linarith, fun N hN => ?_⟩
  set U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
  set U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
  have hsm := I.hsmooth_per N hN
  have hDom2_open : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p.ofLp 0 ∈ U_s ∧ p.ofLp 1 ∈ U_c} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous)
  have hDom3_open : IsOpen {p : EuclideanSpace ℝ (Fin 3) | p.ofLp 1 ∈ U_s ∧ p.ofLp 2 ∈ U_c} :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous)
  have hBφ_cd : ContDiffOn ℝ ∞ (Function.uncurry (I.Bφ N)) (U_s ×ˢ U_c) := by
    have hcomp := (hsm.2.2.2.2.1.of_le (by simp)).comp ((prod2ToEuc.contDiff (n := ∞)).contDiffOn (s := U_s ×ˢ U_c))
      (fun p hp => by simpa [prod2ToEuc, U_s, U_c] using hp)
    exact hcomp.congr fun p _ => by simp [Function.uncurry, prod2ToEuc]
  have hBs_cd : ContDiffOn ℝ ∞ (Function.uncurry (I.Bs N)) (U_s ×ˢ U_c) := by
    have hcomp := (hsm.2.2.2.2.2.1.of_le (by simp)).comp ((prod2ToEuc.contDiff (n := ∞)).contDiffOn (s := U_s ×ˢ U_c))
      (fun p hp => by simpa [prod2ToEuc, U_s, U_c] using hp)
    exact hcomp.congr fun p _ => by simp [Function.uncurry, prod2ToEuc]
  have h4_transfer : ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ),
      ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => G (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3))
        {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c} →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
        (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) := by
    intro G hG
    have hcomp := (hG.of_le (by simp)).comp
      ((prod4ToEuc.contDiff (n := ∞)).contDiffOn (s := Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)))
      (fun p hp => by simpa [prod4ToEuc, U_s, U_c] using hp.2.2)
    exact hcomp.congr fun p _ => by simp [prod4ToEuc]
  have h3_cd : ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ),
      ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 4) => G (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) (p.ofLp 3))
        {p | p.ofLp 2 ∈ U_s ∧ p.ofLp 3 ∈ U_c} →
      ∀ θ : ℝ, ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => G θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2))
        {p : EuclideanSpace ℝ (Fin 3) | p.ofLp 1 ∈ U_s ∧ p.ofLp 2 ∈ U_c} := by
    intro G hG θ
    let emb : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun q =>
      WithLp.toLp 2 ![θ, q.ofLp 0, q.ofLp 1, q.ofLp 2]
    have hemb_cd : ContDiff ℝ ∞ emb := by
      have hfn : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 3) => (![θ, q.ofLp 0, q.ofLp 1, q.ofLp 2] : Fin 4 → ℝ)) := by
        rw [contDiff_pi]
        intro i; fin_cases i
        · exact contDiff_const
        · exact (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
        · exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hfn
    have hcomp := (hG.of_le (by simp)).comp
      (hemb_cd.contDiffOn (s := {p : EuclideanSpace ℝ (Fin 3) | p.ofLp 1 ∈ U_s ∧ p.ofLp 2 ∈ U_c}))
      (fun q hq => by simpa [emb, U_s, U_c] using hq)
    exact hcomp.congr fun q _ => by simp [emb]
  refine ⟨hBφ_cd, hBs_cd, h4_transfer _ hsm.1, h4_transfer _ hsm.2.1,
    h4_transfer _ hsm.2.2.1, h4_transfer _ hsm.2.2.2.1, ?_, ?_⟩
  · intro k hk p hp
    have hCk_le : C_raw k * (2 : ℝ) ^ k ≤ M := by
      have h1 := Finset.single_le_sum (fun j _ => mul_nonneg (hC_nn j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      dsimp only [M]; linarith
    have hL2 : ‖prod2ToEuc‖ ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) norm_prod2ToEuc_le k
    have hbd2 := (hC_bd k N hN).1 (prod2ToEuc p) (by simpa [prod2ToEuc, U_s] using hp.1)
      (by simpa [prod2ToEuc, U_c] using hp.2)
    constructor
    · have h1 := norm_iteratedFDeriv_comp_clm_mul prod2ToEuc hDom2_open (hsm.2.2.2.2.1.of_le (by simp))
        (x := p) (by simpa [prod2ToEuc, U_s, U_c] using hp) k
      have heq : ((fun q : EuclideanSpace ℝ (Fin 2) => I.Bφ N (q.ofLp 0) (q.ofLp 1)) ∘ prod2ToEuc) =
          Function.uncurry (I.Bφ N) := by ext q; simp [prod2ToEuc, Function.uncurry]
      rw [heq] at h1
      calc _ ≤ (C_raw k * (etaN N) ^ 2) * (2 : ℝ) ^ k :=
            h1.trans (mul_le_mul hbd2.1 hL2 (pow_nonneg (norm_nonneg _) k) (mul_nonneg (hC_nn k) (sq_nonneg _)))
        _ = (C_raw k * (2 : ℝ) ^ k) * (etaN N) ^ 2 := by ring
        _ ≤ M * (etaN N) ^ 2 := mul_le_mul_of_nonneg_right hCk_le (sq_nonneg _)
    · have h1 := norm_iteratedFDeriv_comp_clm_mul prod2ToEuc hDom2_open (hsm.2.2.2.2.2.1.of_le (by simp))
        (x := p) (by simpa [prod2ToEuc, U_s, U_c] using hp) k
      have heq : ((fun q : EuclideanSpace ℝ (Fin 2) => I.Bs N (q.ofLp 0) (q.ofLp 1)) ∘ prod2ToEuc) =
          Function.uncurry (I.Bs N) := by ext q; simp [prod2ToEuc, Function.uncurry]
      rw [heq] at h1
      have hμ_nn : 0 ≤ muN N := by unfold muN; positivity
      calc _ ≤ (C_raw k * muN N) * (2 : ℝ) ^ k :=
            h1.trans (mul_le_mul hbd2.2 hL2 (pow_nonneg (norm_nonneg _) k) (mul_nonneg (hC_nn k) hμ_nn))
        _ = (C_raw k * (2 : ℝ) ^ k) * muN N := by ring
        _ ≤ M * muN N := mul_le_mul_of_nonneg_right hCk_le hμ_nn
  · intro θ k hk p hp
    have hCk_le : C_raw k * (2 : ℝ) ^ k ≤ M := by
      have h1 := Finset.single_le_sum (fun j _ => mul_nonneg (hC_nn j) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
      dsimp only [M]; linarith
    have hL3 : ‖prod3ToEuc‖ ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (norm_nonneg _) norm_prod3ToEuc_le k
    have hbd3 := (hC_bd k N hN).2 θ (prod3ToEuc p) (by simpa [prod3ToEuc, U_s] using hp.2.1)
      (by simpa [prod3ToEuc, U_c] using hp.2.2)
    have hη_nn : 0 ≤ etaN N := by unfold etaN; positivity
    have hstep : ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ) (scale : ℝ), 0 ≤ scale →
        ContDiffOn ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 4) => G (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3))
          {q | q.ofLp 2 ∈ U_s ∧ q.ofLp 3 ∈ U_c} →
        ‖iteratedFDeriv ℝ k (fun q : EuclideanSpace ℝ (Fin 3) => G θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2))
          (prod3ToEuc p)‖ ≤ C_raw k * scale →
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => G θ q.1 q.2.1 q.2.2) p‖ ≤ M * scale := by
      intro G scale hsc hG hGb
      have h1 := norm_iteratedFDeriv_comp_clm_mul prod3ToEuc hDom3_open (h3_cd G hG θ)
        (x := p) (by simpa [prod3ToEuc] using hp.2) k
      have heq : ((fun q : EuclideanSpace ℝ (Fin 3) => G θ (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ∘ prod3ToEuc) =
          fun q : ℝ × ℝ × ℝ => G θ q.1 q.2.1 q.2.2 := by ext q; simp [prod3ToEuc]
      rw [heq] at h1
      calc _ ≤ (C_raw k * scale) * (2 : ℝ) ^ k :=
            h1.trans (mul_le_mul hGb hL3 (pow_nonneg (norm_nonneg _) k) (mul_nonneg (hC_nn k) hsc))
        _ = (C_raw k * (2 : ℝ) ^ k) * scale := by ring
        _ ≤ M * scale := mul_le_mul_of_nonneg_right hCk_le hsc
    exact ⟨hstep _ _ hη_nn hsm.1 hbd3.1,
           hstep _ _ hη_nn hsm.2.1 hbd3.2.1,
           hstep _ _ (pow_nonneg hη_nn 7) hsm.2.2.1 hbd3.2.2.1,
           hstep _ _ (pow_nonneg hη_nn 7) hsm.2.2.2.1 hbd3.2.2.2⟩

/-! ### Helper 2: Local Slope Bounds for `F_lim` Around `(c₀, s₀)` -/

lemma BandInput.exists_lim_box (I : BandInput) :
    ∃ (δ_s_lim δ_c_lim b_lo b_hi : ℝ),
      0 < δ_s_lim ∧ δ_s_lim ≤ I.δ / 4 ∧
      0 < δ_c_lim ∧ δ_c_lim ≤ I.δ / 4 ∧
      0 < b_lo ∧ b_lo ≤ b_hi ∧
      (2 * |I.a_c|) * δ_c_lim ≤ b_lo * δ_s_lim / 8 ∧
      ∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim),
        ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
          deriv (I.F_lim c) s ≤ -b_lo ∧ -b_hi ≤ deriv (I.F_lim c) s := by
  have hU_open : IsOpen (Ioo (I.c₀ - I.δ) (I.c₀ + I.δ) ×ˢ Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)) :=
    isOpen_Ioo.prod isOpen_Ioo
  have hpS_cd : ContDiffOn ℝ ∞ (pderivS (Function.uncurry I.F_lim))
      (Ioo (I.c₀ - I.δ) (I.c₀ + I.δ) ×ˢ Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)) :=
    contDiffOn_pderivS hU_open I.hFlim_cd
  have hcont : ContinuousAt (pderivS (Function.uncurry I.F_lim)) (I.c₀, I.s₀) :=
    (hpS_cd.contDiffAt (hU_open.mem_nhds ⟨⟨by linarith [I.hδ], by linarith [I.hδ]⟩,
      ⟨by linarith [I.hδ], by linarith [I.hδ]⟩⟩)).continuousAt
  set d₀ : ℝ := -deriv (I.F_lim I.c₀) I.s₀
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [I.hFlim_ds_neg]
  have hpS_at0 : pderivS (Function.uncurry I.F_lim) (I.c₀, I.s₀) = -d₀ := by
    dsimp only [pderivS, Function.uncurry, d₀]; ring
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hcont (d₀ / 2) (by positivity)
  let δ_s_lim : ℝ := min (I.δ / 4) (r / 2)
  have hδs_pos : 0 < δ_s_lim := lt_min (by linarith [I.hδ]) (by positivity)
  let b_lo : ℝ := d₀ / 2
  let b_hi : ℝ := 2 * d₀
  have ha_pos : 0 < |I.a_c| := abs_pos.mpr I.ha_c_ne
  let δ_c_lim : ℝ := min δ_s_lim (b_lo * δ_s_lim / (16 * |I.a_c|))
  have hδc_pos : 0 < δ_c_lim := lt_min hδs_pos (by positivity)
  refine ⟨δ_s_lim, δ_c_lim, b_lo, b_hi, hδs_pos, min_le_left _ _,
    hδc_pos, (min_le_left _ _).trans (min_le_left _ _),
    by positivity, by dsimp only [b_lo, b_hi]; linarith, ?_, ?_⟩
  · have h1 : δ_c_lim ≤ b_lo * δ_s_lim / (16 * |I.a_c|) := min_le_right _ _
    have h2 : (16 * |I.a_c|) * δ_c_lim ≤ b_lo * δ_s_lim := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * |I.a_c|)).mp h1
      linarith
    linarith
  · intro c hc s hs
    have hdist : dist (c, s) (I.c₀, I.s₀) < r := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      have h1 : |c - I.c₀| ≤ r / 2 :=
        (abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩).trans
          ((min_le_left _ _).trans (min_le_right _ _))
      have h2 : |s - I.s₀| ≤ r / 2 :=
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (min_le_right _ _)
      exact (max_le h1 h2).trans_lt (by linarith)
    have hclose := hr hdist
    rw [Real.dist_eq, hpS_at0] at hclose
    have h1 := abs_lt.mp hclose
    change pderivS (Function.uncurry I.F_lim) (c, s) ≤ -b_lo ∧
      -b_hi ≤ pderivS (Function.uncurry I.F_lim) (c, s)
    dsimp only [b_lo, b_hi]
    constructor <;> linarith

/-! ### Output Package & Main Unified Band Assembly Theorem -/

/-- Complete output of `abstract_band_assembly` for a single attracting band `I : BandInput`. -/
structure BandOutput (I : BandInput) where
  δ₁ : ℝ
  hδ₁_pos : 0 < δ₁
  hδ₁_le : δ₁ ≤ I.δ / 4
  N_band : ℕ
  hN_band_ge : max I.N₀ 20 ≤ N_band
  l : ℝ
  u : ℝ
  C_err : ℝ
  C_lip : ℝ
  hl_pos : 0 < l
  hu_nn : 0 ≤ u
  hCerr_nn : 0 ≤ C_err
  hClip_nn : 0 ≤ C_lip
  α : ℕ → ℝ → ℝ
  β : ℕ → ℝ → ℝ
  hα_cont : ∀ N ≥ N_band, ContinuousOn (α N) (Icc (I.c₀ - δ₁) (I.c₀ + δ₁))
  hβ_lip : ∀ N ≥ N_band, ∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁), ∀ c' ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
    l * |c' - c| ≤ |β N c' - β N c| ∧ |β N c' - β N c| ≤ u * |c' - c|
  hαβ : ∀ N ≥ N_band, ∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
    |α N c - β N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ)
  hα_lip : ∀ N ≥ N_band, ∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
    IsDioph1D ((N : ℝ) ^ 2) (α N c) →
    ∀ c' ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
      |α N c' - α N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β N c' - β N c|
  /-- For any `N ≥ N_band` and Diophantine `c ∈ [c₀ - δ₁, c₀ + δ₁]`, produces the full
  `C^∞` invariant graph, `C^∞` Diophantine circle conjugacy, `2π`-return contraction, and
  `|θ| ≤ 3π` jointly `C^∞` ODE flow ready for `CollarSuspension.SuspensionData`! -/
  dioph_data : ∀ (N : ℕ), N_band ≤ N →
    ∀ (c : ℝ), c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁) →
      IsDioph1D ((N : ℝ) ^ 2) (α N c) →
      ∃ (s₁ s₂ δ_s q : ℝ)
        (x_sol s_sol : ℝ → ℝ → ℝ → ℝ)
        (h H : ℝ → ℝ),
        let s_lo := I.s₀ - I.δ / 2
        let s_hi := I.s₀ + I.δ / 2
        s_lo + δ_s < s₁ ∧ s₁ < s₂ ∧ s₂ < s_hi - δ_s ∧ 0 ≤ δ_s ∧ 0 < q ∧ q < 1 ∧
        -- `Δφ, Δs` Lipschitz & `δ_s` bounds on `Icc s₁ s₂` / `Ioo s_lo s_hi`
        (∀ θ x₁ s₁' x₂ s₂', s₁' ∈ Icc s₁ s₂ → s₂' ∈ Icc s₁ s₂ →
          |I.Δφ N θ x₁ s₁' c - I.Δφ N θ x₂ s₂' c| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|) ∧
          |I.Δs N θ x₁ s₁' c - I.Δs N θ x₂ s₂' c| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|)) ∧
        (∀ θ x s, s ∈ Ioo s_lo s_hi → |I.Δs N θ x s c| ≤ δ_s) ∧
        -- Jointly `C^∞` `|θ| ≤ 3π` ODE flow `(x_sol, s_sol)`
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => x_sol p.1 p.2.1 p.2.2)
          {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_sol p.1 p.2.1 p.2.2)
          {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
        (∀ x₀ s₀', s₀' ∈ Ioo s_lo s_hi → x_sol 0 x₀ s₀' = x₀ ∧ s_sol 0 x₀ s₀' = s₀') ∧
        (∀ θ x₀ s₀', |θ| ≤ 3 * Real.pi → s₀' ∈ Icc s₁ s₂ → s_sol θ x₀ s₀' ∈ Ioo (s_lo + δ_s) (s_hi - δ_s)) ∧
        (∀ x₀ s₀', s₀' ∈ Icc s₁ s₂ → ∀ θ, |θ| ≤ 3 * Real.pi →
          HasDerivAt (fun τ => x_sol τ x₀ s₀')
            (2 * (N : ℝ) + s_sol θ x₀ s₀' + I.Bφ N (s_sol θ x₀ s₀') c +
              I.Rφ N θ (x_sol θ x₀ s₀') (s_sol θ x₀ s₀') c) θ ∧
          HasDerivAt (fun τ => s_sol τ x₀ s₀')
            (I.Bs N (s_sol θ x₀ s₀') c + I.Rs N θ (x_sol θ x₀ s₀') (s_sol θ x₀ s₀') c) θ) ∧
        (∀ θ x₀ s₀', |θ| ≤ 3 * Real.pi → s₀' ∈ Icc s₁ s₂ →
          x_sol θ (x₀ + 2 * Real.pi) s₀' = x_sol θ x₀ s₀' + 2 * Real.pi ∧
          s_sol θ (x₀ + 2 * Real.pi) s₀' = s_sol θ x₀ s₀') ∧
        -- `C^∞` invariant graph `h` + slice containment + monotonicity + strip contraction
        ContDiff ℝ ∞ h ∧
        (∀ u, h (u + 1) = h u) ∧
        (∀ u, h u ∈ Ioo s₁ s₂) ∧
        (∀ θ u, |θ| ≤ 3 * Real.pi → s_sol θ (2 * Real.pi * u) (h u) ∈ Ioo (s₁ + 2 * δ_s) (s₂ - 2 * δ_s)) ∧
        (∀ u, s_sol (2 * Real.pi) (2 * Real.pi * u) (h u) =
          h (x_sol (2 * Real.pi) (2 * Real.pi * u) (h u) / (2 * Real.pi))) ∧
        (∀ θ u, |θ| ≤ 3 * Real.pi →
          0 < deriv (fun w =>
            x_sol θ (2 * Real.pi * w) (h w) +
              I.Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c) u) ∧
        (∀ u s, s ∈ Icc s₁ s₂ →
          s_sol (2 * Real.pi) (2 * Real.pi * u) s ∈ Icc s₁ s₂ ∧
          |s_sol (2 * Real.pi) (2 * Real.pi * u) s -
            h (x_sol (2 * Real.pi) (2 * Real.pi * u) s / (2 * Real.pi))| ≤ q * |s - h u|) ∧
        -- `C^∞` Diophantine circle conjugacy `H`
        ContDiff ℝ ∞ H ∧
        (∀ u, H (u + 1) = H u + 1) ∧
        (∀ u, 0 < deriv H u) ∧
        (∀ u, H (u + α N c) = x_sol (2 * Real.pi) (2 * Real.pi * H u) (h (H u)) / (2 * Real.pi))

/-! ### Helper 3: `BandReturnData` (`ReturnODE` + Implicit Zero Branch `s_star`) -/

private structure BandReturnData (I : BandInput) where
  δ_s_lim : ℝ
  δ₁ : ℝ
  b_lo : ℝ
  b_hi : ℝ
  C_B : ℝ
  C_R : ℝ
  C_Δ : ℝ
  C_F : ℝ
  C_Ω : ℝ
  C_err_ode : ℝ
  C_F_bd : ℝ
  N_ret : ℕ
  hδs_pos : 0 < δ_s_lim
  hδs_le : δ_s_lim ≤ I.δ / 4
  hδ₁_pos : 0 < δ₁
  hδ₁_le : δ₁ ≤ I.δ / 4
  hblo_pos : 0 < b_lo
  hbhi_ge : b_lo ≤ b_hi
  hCB : 1 ≤ C_B
  hCR : 0 ≤ C_R
  hCΔ : 0 ≤ C_Δ
  hCF : 0 < C_F
  hCΩ : 0 < C_Ω
  hCerr_ode : 0 < C_err_ode
  hCF_bd : 1 ≤ C_F_bd
  hN_ret : max I.N₀ 20 ≤ N_ret
  s_aut : ℕ → ℝ → ℝ → ℝ → ℝ
  X_ret : ℕ → ℝ → ℝ → ℝ → ℝ
  S_ret : ℕ → ℝ → ℝ → ℝ → ℝ
  s_star : ℕ → ℝ → ℝ
  -- Properties for every `N ≥ N_ret`:
  hprod_all : ∀ N ≥ N_ret,
    let U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
    let U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
    ContDiffOn ℝ ∞ (Function.uncurry (I.Bφ N)) (U_s ×ˢ U_c) ∧
    ContDiffOn ℝ ∞ (Function.uncurry (I.Bs N)) (U_s ×ˢ U_c) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Δφ N p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Δs N p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Rφ N p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => I.Rs N p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) ∧
    (∀ k ≤ 51, ∀ p ∈ U_s ×ˢ U_c,
      ‖iteratedFDeriv ℝ k (Function.uncurry (I.Bφ N)) p‖ ≤ C_B * (etaN N) ^ 2 ∧
      ‖iteratedFDeriv ℝ k (Function.uncurry (I.Bs N)) p‖ ≤ C_B * muN N) ∧
    (∀ θ : ℝ, ∀ k ≤ 51, ∀ p ∈ Set.univ ×ˢ (U_s ×ˢ U_c),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Δφ N θ q.1 q.2.1 q.2.2) p‖ ≤ C_Δ * etaN N ∧
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Δs N θ q.1 q.2.1 q.2.2) p‖ ≤ C_Δ * etaN N ∧
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Rφ N θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * (etaN N) ^ 7 ∧
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => I.Rs N θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * (etaN N) ^ 7)
  hret_all : ∀ N ≥ N_ret,
    let U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
    let U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
    let U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
    let F_aut : ℝ → ℝ → ℝ := fun s c => (s_aut N (2 * Real.pi) s c - s) / muN N
    let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
      2 * Real.pi * (2 * (N : ℝ)) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_aut N θ s c + I.Bφ N (s_aut N θ s c) c)
    let e : ℝ → ℝ → ℝ → ℝ := fun x s c => X_ret N x s c - x - Ω_aut s c
    let f : ℝ → ℝ → ℝ → ℝ := fun x s c => S_ret N x s c - s - muN N * F_aut s c
    ContDiffOn ℝ ∞ (Function.uncurry F_aut) (U_s' ×ˢ U_c') ∧
    ContDiffOn ℝ ∞ (Function.uncurry Ω_aut) (U_s' ×ˢ U_c') ∧
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (X_ret N p.1 p.2.1 p.2.2, S_ret N p.1 p.2.1 p.2.2))
      (Set.univ ×ˢ (U_s' ×ˢ U_c')) ∧
    (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
      X_ret N (x + 2 * Real.pi) s c = X_ret N x s c + 2 * Real.pi ∧
      S_ret N (x + 2 * Real.pi) s c = S_ret N x s c) ∧
    (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
      ∃ x_t s_t : ℝ → ℝ, x_t 0 = x ∧ s_t 0 = s ∧
        x_t (2 * Real.pi) = X_ret N x s c ∧ s_t (2 * Real.pi) = S_ret N x s c ∧
        ∀ θ ∈ Icc 0 (2 * Real.pi), s_t θ ∈ U_s ∧
          HasDerivAt x_t (2 * (N : ℝ) + s_t θ + I.Bφ N (s_t θ) c + I.Rφ N θ (x_t θ) (s_t θ) c) θ ∧
          HasDerivAt s_t (I.Bs N (s_t θ) c + I.Rs N θ (x_t θ) (s_t θ) c) θ) ∧
    (∀ k ≤ 50, ∀ p ∈ U_s' ×ˢ U_c',
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) p‖ ≤
        C_F * muN N ∧
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (2 * (N : ℝ) + q.1)) p‖ ≤
        C_Ω * (muN N + (etaN N) ^ 2) ∧
      ‖iteratedFDeriv ℝ k (Function.uncurry F_aut) p‖ ≤ C_F_bd) ∧
    (∀ k ≤ 50, ∀ p ∈ Set.univ ×ˢ (U_s' ×ˢ U_c'),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => (e q.1 q.2.1 q.2.2, f q.1 q.2.1 q.2.2)) p‖ ≤
        C_err_ode * (etaN N) ^ 7) ∧
    (∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
      s_star N c ∈ Icc (I.s₀ - δ_s_lim / 2) (I.s₀ + δ_s_lim / 2) ∧
      F_aut (s_star N c) c = 0) ∧
    (∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁), ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
      deriv (fun s' => F_aut s' c) s ≤ -(b_lo / 2) ∧ -(2 * b_hi) ≤ deriv (fun s' => F_aut s' c) s) ∧
    (∀ c ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁), ∀ c' ∈ Icc (I.c₀ - δ₁) (I.c₀ + δ₁),
      ((|I.a_c| / 2) / (2 * b_hi)) * |c' - c| ≤ |s_star N c' - s_star N c| ∧
      |s_star N c' - s_star N c| ≤ ((2 * |I.a_c|) / (b_lo / 2)) * |c' - c|)

set_option maxHeartbeats 800000 in
private lemma build_bandReturnData (I : BandInput) : Nonempty (BandReturnData I) := by
  classical
  obtain ⟨C_B, C_R, C_Δ, hCB, hCR, hCΔ, hprod⟩ := I.prod_smooth_and_bounds 51
  obtain ⟨δ_s_lim, δ_c_lim, b_lo, b_hi, hδs_pos, hδs_le, hδc_pos, hδc_le,
    hblo_pos, hbhi_ge, hδ_small, hFlim_ds⟩ := I.exists_lim_box
  obtain ⟨C_F, hCF_pos, C_Ω, hCΩ_pos, haut⟩ := autonomous_return_flow 50 (by omega) hCB
  obtain ⟨C_err_ode, hCerr_pos, hfull⟩ := full_return_map_perturbation 50 (by omega) hCB hCR
  -- Thresholds for `N`:
  have hha_pos : 0 < |I.a_c| := abs_pos.mpr I.ha_c_ne
  let ε_slope : ℝ := min (b_lo / 4) (min (|I.a_c| / 4) (b_lo * δ_s_lim / 16))
  have hε_sl_pos : 0 < ε_slope := by
    dsimp only [ε_slope]; positivity
  -- Uniform convergence of `2π Bs / μ → F_lim` at `(k, l) ∈ {(0, 0), (1, 0), (0, 1)}`:
  have ht00 := (Metric.tendstoUniformlyOn_iff.mp (I.htend_Bs 0 0)) (ε_slope / 2) (by positivity)
  have ht10 := (Metric.tendstoUniformlyOn_iff.mp (I.htend_Bs 1 0)) (ε_slope / 2) (by positivity)
  have ht01 := (Metric.tendstoUniformlyOn_iff.mp (I.htend_Bs 0 1)) (ε_slope / 2) (by positivity)
  have hmu_small1 : ∀ᶠ N : ℕ in atTop,
      2 * Real.pi * (C_B * muN N + C_R * (etaN N) ^ 7) < (I.δ / 2) / 2 := by
    have ht : Tendsto (fun N : ℕ => 2 * Real.pi * (C_B * muN N + C_R * (etaN N) ^ 7)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N => C_B * muN N) atTop (nhds 0) := by simpa using tendsto_muN.const_mul C_B
      have h2 : Tendsto (fun N => C_R * (etaN N) ^ 7) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 7 ≠ 0)] using (tendsto_etaN.pow 7).const_mul C_R
      simpa using (h1.add h2).const_mul (2 * Real.pi)
    exact ht.eventually (Iio_mem_nhds (by linarith [I.hδ]))
  have hmu_small2 : ∀ᶠ N : ℕ in atTop, C_F * muN N < ε_slope / 2 := by
    have ht : Tendsto (fun N => C_F * muN N) atTop (nhds 0) := by simpa using tendsto_muN.const_mul C_F
    exact ht.eventually (Iio_mem_nhds (by positivity))
  have hev := (ht00.and (ht10.and (ht01.and (hmu_small1.and hmu_small2))))
  obtain ⟨N_ev, hNev⟩ := Filter.eventually_atTop.mp hev
  let N_ret : ℕ := max (max I.N₀ 20) N_ev
  have hN_ret_ge : max I.N₀ 20 ≤ N_ret := le_max_left _ _
  -- Construct `s_aut`, `X_ret`, `S_ret`, `s_star` for each `N ≥ N_ret`!
  let U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
  let U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
  let U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
  let U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
  let C_F_bd : ℝ := 2 * Real.pi * C_B + C_F + 1
  have hCF_bd : 1 ≤ C_F_bd := by dsimp only [C_F_bd]; nlinarith [Real.pi_pos, hCB, hCF_pos]
  have hex_N : ∀ N ≥ N_ret,
      ∃ (s_a : ℝ → ℝ → ℝ → ℝ) (Xr Sr : ℝ → ℝ → ℝ → ℝ) (ss : ℝ → ℝ),
        let F_aut : ℝ → ℝ → ℝ := fun s c => (s_a (2 * Real.pi) s c - s) / muN N
        let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
          2 * Real.pi * (2 * (N : ℝ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_a θ s c + I.Bφ N (s_a θ s c) c)
        let e : ℝ → ℝ → ℝ → ℝ := fun x s c => Xr x s c - x - Ω_aut s c
        let f : ℝ → ℝ → ℝ → ℝ := fun x s c => Sr x s c - s - muN N * F_aut s c
        ContDiffOn ℝ ∞ (Function.uncurry F_aut) (U_s' ×ˢ U_c') ∧
        ContDiffOn ℝ ∞ (Function.uncurry Ω_aut) (U_s' ×ˢ U_c') ∧
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (Xr p.1 p.2.1 p.2.2, Sr p.1 p.2.1 p.2.2))
          (Set.univ ×ˢ (U_s' ×ˢ U_c')) ∧
        (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
          Xr (x + 2 * Real.pi) s c = Xr x s c + 2 * Real.pi ∧
          Sr (x + 2 * Real.pi) s c = Sr x s c) ∧
        (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
          ∃ x_t s_t : ℝ → ℝ, x_t 0 = x ∧ s_t 0 = s ∧
            x_t (2 * Real.pi) = Xr x s c ∧ s_t (2 * Real.pi) = Sr x s c ∧
            ∀ θ ∈ Icc 0 (2 * Real.pi), s_t θ ∈ U_s ∧
              HasDerivAt x_t (2 * (N : ℝ) + s_t θ + I.Bφ N (s_t θ) c + I.Rφ N θ (x_t θ) (s_t θ) c) θ ∧
              HasDerivAt s_t (I.Bs N (s_t θ) c + I.Rs N θ (x_t θ) (s_t θ) c) θ) ∧
        (∀ k ≤ 50, ∀ p ∈ U_s' ×ˢ U_c',
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) p‖ ≤
            C_F * muN N ∧
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (2 * (N : ℝ) + q.1)) p‖ ≤
            C_Ω * (muN N + (etaN N) ^ 2) ∧
          ‖iteratedFDeriv ℝ k (Function.uncurry F_aut) p‖ ≤ C_F_bd) ∧
        (∀ k ≤ 50, ∀ p ∈ Set.univ ×ˢ (U_s' ×ˢ U_c'),
          ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => (e q.1 q.2.1 q.2.2, f q.1 q.2.1 q.2.2)) p‖ ≤
            C_err_ode * (etaN N) ^ 7) ∧
        (∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim),
          ss c ∈ Icc (I.s₀ - δ_s_lim / 2) (I.s₀ + δ_s_lim / 2) ∧
          F_aut (ss c) c = 0) ∧
        (∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim), ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
          deriv (fun s' => F_aut s' c) s ≤ -(b_lo / 2) ∧ -(2 * b_hi) ≤ deriv (fun s' => F_aut s' c) s) ∧
        (∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim), ∀ c' ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim),
          ((|I.a_c| / 2) / (2 * b_hi)) * |c' - c| ≤ |ss c' - ss c| ∧
          |ss c' - ss c| ≤ ((2 * |I.a_c|) / (b_lo / 2)) * |c' - c|) := by
    intro N hN
    have hN0 : I.N₀ ≤ N := le_trans (le_trans (le_max_left _ _) hN_ret_ge) hN
    have hN20 : 20 ≤ N := le_trans (le_trans (le_max_right _ _) hN_ret_ge) hN
    have hN1 : 1 ≤ N := by omega
    have hNev_N := hNev N (le_trans (le_max_right _ _) hN)
    obtain ⟨h00, h10, h01, hsm1, hsm2⟩ := hNev_N
    have hpN := hprod N hN0
    have hsm_per := I.hsmooth_per N hN0
    have hμ_pos : 0 < muN N := muN_pos hN1
    have hη_pos : 0 < etaN N := etaN_pos hN1
    have hμη : muN N ≤ etaN N := muN_le_etaN hN1
    have hη1 : etaN N ≤ 1 := etaN_le_one hN1
    have hε0 : 0 ≤ (etaN N) ^ 7 := pow_nonneg hη_pos.le 7
    have hε1 : (etaN N) ^ 7 ≤ 1 := pow_le_one₀ hη_pos.le hη1
    have hδ_half : 0 < I.δ / 2 := by linarith [I.hδ]
    have hUs_eq : Ioo (I.s₀ - 2 * (I.δ / 2)) (I.s₀ + 2 * (I.δ / 2)) = U_s := by
      dsimp only [U_s]; ring_nf
    have hUc_eq : Ioo (I.c₀ - 2 * (I.δ / 2)) (I.c₀ + 2 * (I.δ / 2)) = U_c := by
      dsimp only [U_c]; ring_nf
    have hUs'_eq : Ioo (I.s₀ - 5 * (I.δ / 2) / 4) (I.s₀ + 5 * (I.δ / 2) / 4) = U_s' := by
      dsimp only [U_s']; ring_nf
    have hUc'_eq : Ioo (I.c₀ - 3 * (I.δ / 2) / 2) (I.c₀ + 3 * (I.δ / 2) / 2) = U_c' := by
      dsimp only [U_c']; ring_nf
    have hsm_aut : 2 * Real.pi * (C_B * muN N) < (I.δ / 2) / 2 := by
      have : 0 ≤ C_R * (etaN N) ^ 7 := mul_nonneg hCR hε0
      nlinarith [Real.pi_pos]
    obtain ⟨_, _, s_a1, hs1_0, hs1_ode, _, hF1_cd, hΩ1_cd, _, hF1_diff, hΩ1_diff⟩ :=
      haut (s₀ := I.s₀) (c₀ := I.c₀) (δ := I.δ / 2) (δ_c := I.δ / 2) (μ := muN N) (η := etaN N)
        (ω₀ := 2 * (N : ℝ)) hδ_half hδ_half hμ_pos hμη hη1
        (by rw [hUs_eq, hUc_eq]; exact hpN.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.2.2.2.2.2.1) hsm_aut
    obtain ⟨s_a2, Xr, Sr, hs2_ode, htraj, hXS_cd, hXS_per, hef_bd⟩ :=
      hfull (s₀ := I.s₀) (c₀ := I.c₀) (δ := I.δ / 2) (δ_c := I.δ / 2)
        (μ := muN N) (η := etaN N) (ε := (etaN N) ^ 7) (ω₀ := 2 * (N : ℝ))
        hδ_half hδ_half hμ_pos hμη hη1 hε0 hε1
        (by rw [hUs_eq, hUc_eq]; exact hpN.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.2.2.2.2.2.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.2.2.2.1)
        (by rw [hUs_eq, hUc_eq]; exact hpN.2.2.2.2.2.1)
        (fun θ x s c => (hsm_per.2.2.2.2.2.2.2.2.1 θ x s c).2)
        (fun θ x s c => (hsm_per.2.2.2.2.2.2.2.2.2 θ x s c).2)
        (fun θ _ k hk p hp => by
          rw [hUs_eq, hUc_eq] at hp
          have hb := hpN.2.2.2.2.2.2.2 θ k (by omega) p hp
          exact ⟨hb.2.2.1, hb.2.2.2⟩) hsm1
    -- Verify `s_a1 θ s c = s_a2 θ s c` for `θ ∈ [0, 2π]` and `(s, c) ∈ U_s' ×ˢ U_c'` by ODE uniqueness!
    have hsa_eq : ∀ s ∈ U_s', ∀ c ∈ U_c', ∀ θ ∈ Icc 0 (2 * Real.pi), s_a1 θ s c = s_a2 θ s c := by
      intro s hs c hc θ hθ
      have hs' : s ∈ Ioo (I.s₀ - 5 * (I.δ / 2) / 4) (I.s₀ + 5 * (I.δ / 2) / 4) := hUs'_eq.symm ▸ hs
      have hc' : c ∈ Ioo (I.c₀ - 3 * (I.δ / 2) / 2) (I.c₀ + 3 * (I.δ / 2) / 2) := hUc'_eq.symm ▸ hc
      have hV2_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (I.Bs N p.1 p.2, (0 : ℝ))) (U_s ×ˢ U_c) :=
        hpN.2.1.prodMk contDiffOn_const
      have huniq := ode_unique_Icc_zero
        (γ₁ := fun t => (s_a1 t s c, c)) (γ₂ := fun t => (s_a2 t s c, c))
        (isOpen_Ioo.prod isOpen_Ioo) ((convex_Ioo _ _).prod (convex_Ioo _ _))
        hV2_cd (by positivity : (0 : ℝ) ≤ C_B) (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        (fun p hp => by
          have h1 := (hpN.2.2.2.2.2.2.1 1 (by omega) p hp).2
          rw [norm_iteratedFDeriv_one] at h1
          have hμ1 : muN N ≤ 1 := hμη.trans hη1
          have h2 : ‖fderiv ℝ (fun q : ℝ × ℝ => (I.Bs N q.1 q.2, (0 : ℝ))) p‖ ≤
              ‖fderiv ℝ (Function.uncurry (I.Bs N)) p‖ := by
            have hcd : ContDiffAt ℝ ∞ (Function.uncurry (I.Bs N)) p :=
              hpN.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)
            have hpr := norm_iteratedFDeriv_prodMk_le hcd (contDiffAt_const (c := (0 : ℝ))) 1
            rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, iteratedFDeriv_const_of_ne one_ne_zero,
              Pi.zero_apply, norm_zero, max_eq_left (norm_nonneg _)] at hpr
            exact hpr
          rw [norm_iteratedFDeriv_one]
          exact h2.trans (h1.trans (mul_le_of_le_one_right (by linarith [hCB] : (0 : ℝ) ≤ C_B) hμ1)))
        (fun t ht => ⟨hUs_eq ▸ (hs1_ode s hs' c hc' t ht).1,
          ⟨by linarith [hc.1, I.hδ], by linarith [hc.2, I.hδ]⟩⟩)
        (fun t ht => ⟨hUs_eq ▸ ((hs2_ode s hs' c hc').2 t ht).1,
          ⟨by linarith [hc.1, I.hδ], by linarith [hc.2, I.hδ]⟩⟩)
        (fun t ht => (hs1_ode s hs' c hc' t ht).2.prodMk (hasDerivAt_const t c))
        (fun t ht => ((hs2_ode s hs' c hc').2 t ht).2.prodMk (hasDerivAt_const t c))
        (by rw [hs1_0 s hs' c hc', (hs2_ode s hs' c hc').1])
        θ hθ
      exact congrArg Prod.fst huniq
    -- Replace `s_a2` with `s_a1` everywhere on `U_s' ×ˢ U_c'`!
    let F_aut : ℝ → ℝ → ℝ := fun s c => (s_a1 (2 * Real.pi) s c - s) / muN N
    let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
      2 * Real.pi * (2 * (N : ℝ)) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_a1 θ s c + I.Bφ N (s_a1 θ s c) c)
    have hF_eq : ∀ s ∈ U_s', ∀ c ∈ U_c', F_aut s c = (s_a2 (2 * Real.pi) s c - s) / muN N :=
      fun s hs c hc => by dsimp only [F_aut]; rw [hsa_eq s hs c hc (2 * Real.pi) ⟨by positivity, le_rfl⟩]
    have hΩ_eq : ∀ s ∈ U_s', ∀ c ∈ U_c', Ω_aut s c =
        2 * Real.pi * (2 * (N : ℝ)) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_a2 θ s c + I.Bφ N (s_a2 θ s c) c) :=
      fun s hs c hc => by
        dsimp only [Ω_aut]; congr 1
        exact intervalIntegral.integral_congr fun θ hθ => by
          rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          rw [hsa_eq s hs c hc θ hθ]
    have hF_cd : ContDiffOn ℝ ∞ (Function.uncurry F_aut) (U_s' ×ˢ U_c') := by
      rwa [hUs'_eq, hUc'_eq] at hF1_cd
    have hΩ_cd : ContDiffOn ℝ ∞ (Function.uncurry Ω_aut) (U_s' ×ˢ U_c') := by
      rwa [hUs'_eq, hUc'_eq] at hΩ1_cd
    have hF_diff : ∀ k ≤ 50, ∀ p ∈ U_s' ×ˢ U_c',
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) p‖ ≤
          C_F * muN N := by
      intro k hk p hp; rw [← hUs'_eq, ← hUc'_eq] at hp; exact hF1_diff k hk p hp
    have hΩ_diff : ∀ k ≤ 50, ∀ p ∈ U_s' ×ˢ U_c',
        ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (2 * (N : ℝ) + q.1)) p‖ ≤
          C_Ω * (muN N + (etaN N) ^ 2) := by
      intro k hk p hp; rw [← hUs'_eq, ← hUc'_eq] at hp; exact hΩ1_diff k hk p hp
    have hF_bound : ∀ k ≤ 50, ∀ p ∈ U_s' ×ˢ U_c',
        ‖iteratedFDeriv ℝ k (Function.uncurry F_aut) p‖ ≤ C_F_bd := by
      intro k hk p hp
      have hpU : p ∈ U_s ×ˢ U_c :=
        ⟨⟨by linarith [hp.1.1, I.hδ], by linarith [hp.1.2, I.hδ]⟩,
         ⟨by linarith [hp.2.1, I.hδ], by linarith [hp.2.2, I.hδ]⟩⟩
      have hopen' : IsOpen (U_s' ×ˢ U_c') := isOpen_Ioo.prod isOpen_Ioo
      have hBs_cd_at : ContDiffAt ℝ k ((2 * Real.pi / muN N) • Function.uncurry (I.Bs N)) p :=
        ((hpN.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpU)).const_smul (2 * Real.pi / muN N)).of_le (by simp)
      have hdiff_cd_at : ContDiffAt ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) p :=
        (((hF_cd.sub (contDiffOn_const.mul (hpN.2.1.mono fun q hq =>
          ⟨⟨by linarith [hq.1.1, I.hδ], by linarith [hq.1.2, I.hδ]⟩,
           ⟨by linarith [hq.2.1, I.hδ], by linarith [hq.2.2, I.hδ]⟩⟩) |>.div_const (muN N)))).contDiffAt
          (hopen'.mem_nhds hp)).of_le (by simp)
      have hsplit : Function.uncurry F_aut =
          (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) +
            ((2 * Real.pi / muN N) • Function.uncurry (I.Bs N)) := by
        funext q; simp only [Function.uncurry, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsplit, iteratedFDeriv_add_apply hdiff_cd_at hBs_cd_at,
        iteratedFDeriv_const_smul_apply ((hpN.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpU)).of_le (by simp))]
      have htri := norm_add_le
        (iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N) p)
        ((2 * Real.pi / muN N) • iteratedFDeriv ℝ k (Function.uncurry (I.Bs N)) p)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi / muN N)] at htri
      have h1 := hF_diff k hk p hp
      have h2 := (hpN.2.2.2.2.2.2.1 k (by omega) p hpU).2
      have h3 : (2 * Real.pi / muN N) * (C_B * muN N) = 2 * Real.pi * C_B := by
        field_simp [hμ_pos.ne']
      have hμ1 : muN N ≤ 1 := hμη.trans hη1
      have h4 : (2 * Real.pi / muN N) * ‖iteratedFDeriv ℝ k (Function.uncurry (I.Bs N)) p‖ ≤ 2 * Real.pi * C_B := by
        calc _ ≤ (2 * Real.pi / muN N) * (C_B * muN N) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = 2 * Real.pi * C_B := h3
      dsimp only [C_F_bd]
      nlinarith [hCF_pos, hμ1]
    -- Close approximation of `F_aut` to `F_lim` at orders `(0, 0), (1, 0), (0, 1)` on `[s₀ - δ_s_lim, s₀ + δ_s_lim] × [c₀ - δ_c_lim, c₀ + δ_c_lim]`!
    have hbox_sub : ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
        ∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim), s ∈ U_s' ∧ c ∈ U_c' ∧ s ∈ U_s ∧ c ∈ U_c := by
      intro s hs c hc
      exact ⟨⟨by linarith [hs.1, hδs_le, I.hδ], by linarith [hs.2, hδs_le, I.hδ]⟩,
             ⟨by linarith [hc.1, hδc_le, I.hδ], by linarith [hc.2, hδc_le, I.hδ]⟩,
             ⟨by linarith [hs.1, hδs_le, I.hδ], by linarith [hs.2, hδs_le, I.hδ]⟩,
             ⟨by linarith [hc.1, hδc_le, I.hδ], by linarith [hc.2, hδc_le, I.hδ]⟩⟩
    have hdiff_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * I.Bs N q.1 q.2 / muN N)
        (U_s' ×ˢ U_c') :=
      hF_cd.sub ((contDiffOn_const.mul (hpN.2.1.mono fun q hq =>
        ⟨⟨by linarith [hq.1.1, I.hδ], by linarith [hq.1.2, I.hδ]⟩,
         ⟨by linarith [hq.2.1, I.hδ], by linarith [hq.2.2, I.hδ]⟩⟩)).div_const (muN N))
    have hF0_close : |F_aut I.s₀ I.c₀| ≤ b_lo * δ_s_lim / 8 := by
      have hs0_m : I.s₀ ∈ U_s' := ⟨by linarith [I.hδ], by linarith [I.hδ]⟩
      have hc0_m : I.c₀ ∈ U_c' := ⟨by linarith [I.hδ], by linarith [I.hδ]⟩
      have h1 := hF_diff 0 (by omega) (I.s₀, I.c₀) ⟨hs0_m, hc0_m⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
      have h2 := h00 (I.s₀, I.c₀) ⟨⟨by linarith [I.hδ], by linarith [I.hδ]⟩,
        ⟨by linarith [I.hδ], by linarith [I.hδ]⟩⟩
      simp only [iteratedDeriv_zero, Real.dist_eq, I.hFlim_zero, zero_sub, abs_neg] at h2
      have htri : |F_aut I.s₀ I.c₀| ≤ |F_aut I.s₀ I.c₀ - 2 * Real.pi * I.Bs N I.s₀ I.c₀ / muN N| +
          |2 * Real.pi * I.Bs N I.s₀ I.c₀ / muN N| := by
        simpa [sub_add_cancel] using abs_add_le
          (F_aut I.s₀ I.c₀ - 2 * Real.pi * I.Bs N I.s₀ I.c₀ / muN N)
          (2 * Real.pi * I.Bs N I.s₀ I.c₀ / muN N)
      have hε_le : ε_slope ≤ b_lo * δ_s_lim / 16 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hF_ds_bd : ∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim),
        ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
          deriv (fun s' => F_aut s' c) s ≤ -(b_lo / 2) ∧ -(2 * b_hi) ≤ deriv (fun s' => F_aut s' c) s := by
      intro c hc s hs
      have ⟨hs', hc', hsU, hcU⟩ := hbox_sub s hs c hc
      have h1 := abs_iteratedDeriv_slice1_le (f := fun s' c' => F_aut s' c' - 2 * Real.pi * I.Bs N s' c' / muN N)
        isOpen_Ioo isOpen_Ioo hdiff_cd hs' hc' 1
      rw [iteratedDeriv_one] at h1
      have h1' : |deriv (fun s' => F_aut s' c) s - deriv (fun s' => 2 * Real.pi * I.Bs N s' c / muN N) s| ≤
          C_F * muN N := by
        have hd1 : DifferentiableAt ℝ (fun s' => F_aut s' c) s :=
          ((hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs', hc'⟩)).comp s
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun s' => 2 * Real.pi * I.Bs N s' c / muN N) s :=
          (((contDiffAt_const.mul ((hpN.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hsU, hcU⟩)).comp s
            (contDiffAt_id.prodMk contDiffAt_const))).div_const (muN N))).differentiableAt (by simp)
        rw [deriv_fun_sub hd1 hd2] at h1
        exact h1.trans (hF_diff 1 (by omega) (s, c) ⟨hs', hc'⟩)
      have h2 := h10 (s, c) ⟨hsU, hcU⟩
      simp only [iteratedDeriv_zero, iteratedDeriv_one, Real.dist_eq] at h2
      have hlim := hFlim_ds c hc s hs
      have hε_le : ε_slope ≤ b_lo / 4 := min_le_left _ _
      have ha1 := abs_le.mp h1'
      have ha2 := abs_lt.mp h2
      constructor <;> linarith
    have hF_dc_bd : ∀ s ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim),
        ∀ c ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim),
          |deriv (fun c' => F_aut s c') c - I.a_c| ≤ ε_slope := by
      intro s hs c hc
      have ⟨hs', hc', hsU, hcU⟩ := hbox_sub s hs c hc
      have h1 := abs_iteratedDeriv_slice2_le (f := fun s' c' => F_aut s' c' - 2 * Real.pi * I.Bs N s' c' / muN N)
        isOpen_Ioo isOpen_Ioo hdiff_cd hs' hc' 1
      rw [iteratedDeriv_one] at h1
      have h1' : |deriv (fun c' => F_aut s c') c - deriv (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c| ≤
          C_F * muN N := by
        have hd1 : DifferentiableAt ℝ (fun c' => F_aut s c') c :=
          ((hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hs', hc'⟩)).comp c
            (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c :=
          (((contDiffAt_const.mul ((hpN.2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hsU, hcU⟩)).comp c
            (contDiffAt_const.prodMk contDiffAt_id))).div_const (muN N))).differentiableAt (by simp)
        rw [deriv_fun_sub hd1 hd2] at h1
        exact h1.trans (hF_diff 1 (by omega) (s, c) ⟨hs', hc'⟩)
      have h2 := h01 (s, c) ⟨hsU, hcU⟩
      simp only [iteratedDeriv_zero, iteratedDeriv_one, Real.dist_eq] at h2
      have hdc_lim : deriv (fun c' => I.F_lim c' s) c = I.a_c := (I.hFlim_dc c hcU s hsU).deriv
      rw [hdc_lim] at h2
      have htri : |deriv (fun c' => F_aut s c') c - I.a_c| ≤
          |deriv (fun c' => F_aut s c') c - deriv (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c| +
          |deriv (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c - I.a_c| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (deriv (fun c' => F_aut s c') c - deriv (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c)
          (deriv (fun c' => 2 * Real.pi * I.Bs N s c' / muN N) c - I.a_c)
      rw [abs_sub_comm] at h2
      linarith
    -- Apply `ParameterTuning.implicit_zero_exists_unique` to `(c, s) ↦ F_aut s c`!
    obtain ⟨ss, hss_mem, hss_zero, hss_lip⟩ := implicit_zero_exists_unique
      (s₀ := I.s₀) (c₀ := I.c₀) (δ₁ := δ_c_lim) (δ₂ := δ_s_lim)
      (b_lo := b_lo / 2) (b_hi := 2 * b_hi) (a_lo := |I.a_c| / 2) (a_hi := 2 * |I.a_c|)
      hδc_pos hδs_pos (by positivity) (by linarith) (by positivity) (by linarith)
      (fun c s => F_aut s c) (by linarith [hF0_close]) (by linarith [hδ_small])
      (fun c hc => by
        have hsub : Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim) ⊆ U_s' := fun s hs => (hbox_sub s hs c hc).1
        exact (hF_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨hsub hs, (hbox_sub I.s₀ ⟨by linarith, by linarith⟩ c hc).2.1⟩))
      (fun c hc s₁ hs₁ s₂ hs₂ hle => by
        rcases eq_or_lt_of_le hle with rfl | hlt
        · simp
        · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun s' => F_aut s' c) hlt
            (hF_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
              fun s hs => ⟨(hbox_sub s ⟨by linarith [hs.1, hs₁.1], by linarith [hs.2, hs₂.2]⟩ c hc).1,
                (hbox_sub I.s₀ ⟨by linarith, by linarith⟩ c hc).2.1⟩)
            (fun s hs => ((hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
              ⟨(hbox_sub s ⟨by linarith [hs.1, hs₁.1], by linarith [hs.2, hs₂.2]⟩ c hc).1,
               (hbox_sub I.s₀ ⟨by linarith, by linarith⟩ c hc).2.1⟩)).comp s
              (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.differentiableWithinAt)
          have hξ_mem : ξ ∈ Icc (I.s₀ - δ_s_lim) (I.s₀ + δ_s_lim) :=
            ⟨by linarith [hξ.1, hs₁.1], by linarith [hξ.2, hs₂.2]⟩
          have hds := hF_ds_bd c hc ξ hξ_mem
          have heq : F_aut s₂ c - F_aut s₁ c = deriv (fun s' => F_aut s' c) ξ * (s₂ - s₁) := by
            rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
          rw [heq]; constructor <;> nlinarith [sub_pos.mpr hlt])
      (fun s hs c₁ hc₁ c₂ hc₂ => by
        have hmvt_c : ∀ a b, a ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim) →
            b ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim) → a ≤ b →
            (|I.a_c| / 2) * (b - a) ≤ |F_aut s b - F_aut s a| ∧ |F_aut s b - F_aut s a| ≤ (2 * |I.a_c|) * (b - a) := by
          intro a b ha hb hle
          rcases eq_or_lt_of_le hle with rfl | hlt
          · simp
          · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun c' => F_aut s c') hlt
              (hF_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
                fun c hc => ⟨(hbox_sub s hs I.c₀ ⟨by linarith, by linarith⟩).1,
                  (hbox_sub s hs c ⟨by linarith [hc.1, ha.1], by linarith [hc.2, hb.2]⟩).2.1⟩)
              (fun c hc => ((hF_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
                ⟨(hbox_sub s hs I.c₀ ⟨by linarith, by linarith⟩).1,
                 (hbox_sub s hs c ⟨by linarith [hc.1, ha.1], by linarith [hc.2, hb.2]⟩).2.1⟩)).comp c
                (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp) |>.differentiableWithinAt)
            have hξ_mem : ξ ∈ Icc (I.c₀ - δ_c_lim) (I.c₀ + δ_c_lim) :=
              ⟨by linarith [hξ.1, ha.1], by linarith [hξ.2, hb.2]⟩
            have hdc := hF_dc_bd s hs ξ hξ_mem
            have hε_le : ε_slope ≤ |I.a_c| / 4 := (min_le_right _ _).trans (min_le_left _ _)
            have heq : F_aut s b - F_aut s a = deriv (fun c' => F_aut s c') ξ * (b - a) := by
              rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
            rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hlt)]
            have hd_lo : |I.a_c| / 2 ≤ |deriv (fun c' => F_aut s c') ξ| := by
              have htri := abs_sub_abs_le_abs_sub I.a_c (deriv (fun c' => F_aut s c') ξ)
              rw [abs_sub_comm] at htri; linarith
            have hd_hi : |deriv (fun c' => F_aut s c') ξ| ≤ 2 * |I.a_c| := by
              have htri := abs_sub_abs_le_abs_sub (deriv (fun c' => F_aut s c') ξ) I.a_c
              linarith
            constructor <;> nlinarith [sub_pos.mpr hlt]
        rcases le_total c₁ c₂ with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hmvt_c c₁ c₂ hc₁ hc₂ hle
        · rw [abs_sub_comm c₂ c₁, abs_sub_comm (F_aut s c₂) (F_aut s c₁), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact hmvt_c c₂ c₁ hc₂ hc₁ hle)
    refine ⟨s_a1, Xr, Sr, ss, hF_cd, hΩ_cd,
      by rwa [hUs'_eq, hUc'_eq] at hXS_cd,
      fun x s hs c hc => hXS_per x s (hUs'_eq.symm ▸ hs) c (hUc'_eq.symm ▸ hc),
      fun x s hs c hc => by
        obtain ⟨xt, st, h1, h2, h3, h4, h5⟩ := htraj x s (hUs'_eq.symm ▸ hs) c (hUc'_eq.symm ▸ hc)
        exact ⟨xt, st, h1, h2, h3, h4, fun θ hθ => by
          have ⟨ha, hb, hc⟩ := h5 θ hθ
          exact ⟨hUs_eq ▸ ha, hb, hc⟩⟩,
      fun k hk p hp => ⟨hF_diff k hk p hp, hΩ_diff k hk p hp, hF_bound k hk p hp⟩,
      fun k hk p hp => ?_,
      fun c hc => ⟨hss_mem c hc, hss_zero c hc⟩, hF_ds_bd, hss_lip⟩
    -- Transfer `hef_bd` from `s_a2` to `s_a1` using local equality on the open set `Set.univ ×ˢ (U_s' ×ˢ U_c')`!
    have hopen3 : IsOpen ((Set.univ : Set ℝ) ×ˢ (U_s' ×ˢ U_c')) := isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hev_ef : (fun q : ℝ × ℝ × ℝ => (Xr q.1 q.2.1 q.2.2 - q.1 - Ω_aut q.2.1 q.2.2,
        Sr q.1 q.2.1 q.2.2 - q.2.1 - muN N * F_aut q.2.1 q.2.2)) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ × ℝ => (Xr q.1 q.2.1 q.2.2 - q.1 -
          (2 * Real.pi * (2 * (N : ℝ)) + ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_a2 θ q.2.1 q.2.2 + I.Bφ N (s_a2 θ q.2.1 q.2.2) q.2.2)),
        Sr q.1 q.2.1 q.2.2 - q.2.1 - muN N * ((s_a2 (2 * Real.pi) q.2.1 q.2.2 - q.2.1) / muN N))) := by
      filter_upwards [hopen3.mem_nhds hp] with q hq
      exact Prod.ext (by dsimp only; rw [hΩ_eq q.2.1 hq.2.1 q.2.2 hq.2.2])
        (by dsimp only; rw [hF_eq q.2.1 hq.2.1 q.2.2 hq.2.2])
    have hev_it := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev_ef k).eq_of_nhds
    rw [hev_it]
    exact hef_bd k hk p ⟨trivial, hUs'_eq.symm ▸ hp.2.1, hUc'_eq.symm ▸ hp.2.2⟩
  refine ⟨⟨δ_s_lim, δ_c_lim, b_lo, b_hi, C_B, C_R, C_Δ, C_F, C_Ω, C_err_ode, C_F_bd, N_ret,
    hδs_pos, hδs_le, hδc_pos, hδc_le, hblo_pos, hbhi_ge, hCB, hCR, hCΔ, hCF_pos, hCΩ_pos,
    hCerr_pos, hCF_bd, hN_ret_ge,
    fun N => if h : N_ret ≤ N then (hex_N N h).choose else fun _ _ _ => 0,
    fun N => if h : N_ret ≤ N then (hex_N N h).choose_spec.choose else fun _ _ _ => 0,
    fun N => if h : N_ret ≤ N then (hex_N N h).choose_spec.choose_spec.choose else fun _ _ _ => 0,
    fun N => if h : N_ret ≤ N then (hex_N N h).choose_spec.choose_spec.choose_spec.choose else fun _ => 0,
    fun N hN => hprod N (le_trans (le_trans (le_max_left _ _) hN_ret_ge) hN),
    fun N hN => by
      simp only [hN, ↓reduceDIte]
      exact (hex_N N hN).choose_spec.choose_spec.choose_spec.choose_spec⟩⟩

/-! ### Helper 4: `IsDioph1D` Shift by an Integer & Centered `StripMap` Construction -/

private lemma isDioph1D_add_int {M₀ α : ℝ} (k : ℤ) (h : IsDioph1D M₀ α) :
    IsDioph1D M₀ (α + (k : ℝ)) := by
  intro q hq
  have h1 := h q hq
  have hdist : distInt ((q : ℝ) * (α + (k : ℝ))) = distInt ((q : ℝ) * α) := by
    have heq : (q : ℝ) * (α + (k : ℝ)) = (q : ℝ) * α + ((q : ℤ) * k : ℤ) := by push_cast; ring
    rw [heq]
    unfold distInt
    rw [round_add_intCast]
    push_cast
    congr 1; ring
  rw [hdist]
  exact h1

private lemma isDioph1D_sub_int {M₀ α : ℝ} (k : ℤ) (h : IsDioph1D M₀ α) :
    IsDioph1D M₀ (α - (k : ℝ)) := by
  simpa [sub_eq_add_neg] using isDioph1D_add_int (-k) h

/-- Linear map `(u, w) ↦ (2π u, w, 0)` used to bound `iterPDeriv` of period-1 return maps. -/
private noncomputable def scale2piCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun p => (2 * Real.pi * p.1, p.2, 0)
      map_add' := fun a b => by ext <;> simp [mul_add]
      map_smul' := fun r a => by ext <;> simp; ring }
    (2 * Real.pi) fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hinner : max |p.2| 0 = |p.2| := max_eq_left (abs_nonneg _)
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, norm_zero,
        hinner, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have h1 : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have h2 : |p.2| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      exact max_le (mul_le_mul_of_nonneg_left h1 (by positivity))
        (h2.trans (le_mul_of_one_le_left (norm_nonneg _) h2pi_ge1))

private lemma norm_scale2piCLM_le : ‖scale2piCLM‖ ≤ 2 * Real.pi :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _


set_option maxHeartbeats 800000 in
private lemma band_mk_stripMap (I : BandInput) (R : BandReturnData I)
    (N : ℕ) (hN_ret : R.N_ret ≤ N)
    (c : ℝ) (hc : c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
    (h4 : (2 * Real.pi * R.C_err_ode) * (etaN N) ^ 7 + (2 + R.C_Ω) * (muN N) ^ 2 < 1 / 2)
    (h5 : (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (1 + (muN N) ^ 2) + (2 + R.C_Ω) * muN N ≤ R.b_lo / 3)
    (h6 : (2 * R.b_hi) * muN N ≤ 1 / 2)
    (h7a : (R.C_err_ode * (etaN N) ^ 7) ≤ (R.b_lo / 6) * muN N * (R.δ_s_lim / 4))
    (h7b : (R.C_err_ode * (etaN N) ^ 7) ≤ (R.b_lo / 6) * muN N)
    (h8 : R.C_F_bd * muN N + R.C_err_ode * (etaN N) ^ 7 ≤ R.δ_s_lim / 4)
    (h9 : (2 + R.C_Ω) * muN N ≤ R.b_lo / 12) :
    let d₀ : ℝ := R.δ_s_lim / 2
    let b₀ : ℝ := R.b_lo / 2
    let C₀ : ℝ := max (max (3 + R.C_Ω) R.C_F_bd) ((2 * Real.pi) ^ 49 * R.C_err_ode + 1)
    ∃ (M : StripMap (-d₀) d₀) (e_ext f_ext : ℝ → ℝ → ℝ),
      let F_aut : ℝ → ℝ → ℝ := fun s c' => (R.s_aut N (2 * Real.pi) s c' - s) / muN N
      let Ω_aut : ℝ → ℝ → ℝ := fun s c' =>
        2 * Real.pi * (2 * (N : ℝ)) +
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.s_aut N θ s c' + I.Bφ N (R.s_aut N θ s c') c')
      let U : ℝ → ℝ := fun w => Ω_aut (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ)
      let V : ℝ → ℝ := fun w => F_aut (R.s_star N c + w) c
      M.L = (muN N) ^ 2 ∧
      (M.contrRate : ℝ) ≤ 1 - (R.b_lo / 4) * muN N ∧
      (∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀),
        M.X u w = R.X_ret N (2 * Real.pi * u) (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ)) ∧
      (∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀),
        M.S u w = R.S_ret N (2 * Real.pi * u) (R.s_star N c + w) c - R.s_star N c) ∧
      (∀ u w, M.X u w = u + U w + e_ext u w) ∧
      (∀ u w, M.S u w = w + muN N * V w + f_ext u w) ∧
      ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) ∧
      ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) ∧
      V 0 = 0 ∧
      (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) ∧
      (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀, |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) ∧
      ContDiffOn ℝ ∞ (Function.uncurry e_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) ∧
      ContDiffOn ℝ ∞ (Function.uncurry f_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) ∧
      (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
        |iterPDeriv p q (Function.uncurry e_ext) (u, w)| ≤ C₀ * (muN N) ^ 3 ∧
        |iterPDeriv p q (Function.uncurry f_ext) (u, w)| ≤ C₀ * (muN N) ^ 3) := by
  set d₀ : ℝ := R.δ_s_lim / 2
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [R.hδs_pos]
  set b₀ : ℝ := R.b_lo / 2
  have hb₀_pos : 0 < b₀ := by dsimp only [b₀]; linarith [R.hblo_pos]
  set C_U_bd : ℝ := 3 + R.C_Ω
  set C_ef_bd : ℝ := (2 * Real.pi) ^ 49 * R.C_err_ode + 1
  set C₀ : ℝ := max (max C_U_bd R.C_F_bd) C_ef_bd
  have hC₀_pos : 0 < C₀ := by
    have hce : 0 < C_ef_bd := by
      dsimp only [C_ef_bd]
      have h1 : 0 ≤ (2 * Real.pi) ^ 49 := by positivity
      nlinarith [R.hCerr_ode]
    exact lt_of_lt_of_le hce (le_max_right _ _)
  have hC₀_ge_U : C_U_bd ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀_ge_F : R.C_F_bd ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₀_ge_ef : C_ef_bd ≤ C₀ := le_max_right _ _
  set U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
  set U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
  set U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
  set U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
  set C_X : ℝ := 2 + R.C_Ω
  have hCX_pos : 0 < C_X := by dsimp only [C_X]; linarith [R.hCΩ]
  have hd02 : R.δ_s_lim / 4 = d₀ / 2 := by dsimp only [d₀]; ring
  rw [hd02] at h7a h8
  have hN1 : 1 ≤ N := by have := R.hN_ret; omega
  have hμ_pos : 0 < muN N := muN_pos hN1
  have hη_pos : 0 < etaN N := etaN_pos hN1
  have hμ1 : muN N ≤ 1 := (muN_le_etaN hN1).trans (etaN_le_one hN1)
  have hη1 : etaN N ≤ 1 := etaN_le_one hN1
  have hη7_μ3 : (etaN N) ^ 7 ≤ (muN N) ^ 3 := etaN_pow7_le_muN_pow3 hN1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨hF_cd, hΩ_cd, hXS_cd, hXS_per, _, hFΩ_bd, hef_bd, hss_prop, hF_ds, _⟩ := R.hret_all N hN_ret
  let F_aut : ℝ → ℝ → ℝ := fun s c' => (R.s_aut N (2 * Real.pi) s c' - s) / muN N
  let Ω_aut : ℝ → ℝ → ℝ := fun s c' =>
    2 * Real.pi * (2 * (N : ℝ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.s_aut N θ s c' + I.Bφ N (R.s_aut N θ s c') c')
  let U : ℝ → ℝ := fun w => Ω_aut (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ)
  let V : ℝ → ℝ := fun w => F_aut (R.s_star N c + w) c
  let e : ℝ → ℝ → ℝ := fun u w =>
    (R.X_ret N (2 * Real.pi * u) (R.s_star N c + w) c - 2 * Real.pi * u - Ω_aut (R.s_star N c + w) c) /
      (2 * Real.pi)
  let f : ℝ → ℝ → ℝ := fun u w =>
    R.S_ret N (2 * Real.pi * u) (R.s_star N c + w) c - (R.s_star N c + w) -
      muN N * F_aut (R.s_star N c + w) c
  have hc_U' : c ∈ U_c' := ⟨by linarith [hc.1, R.hδ₁_le, I.hδ], by linarith [hc.2, R.hδ₁_le, I.hδ]⟩
  have hs_mem_box : ∀ w ∈ Icc (-d₀) d₀, R.s_star N c + w ∈ Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) := by
    intro w hw
    have hss := (hss_prop c hc).1
    exact ⟨by dsimp only [d₀] at hw; linarith [hss.1, hw.1], by dsimp only [d₀] at hw; linarith [hss.2, hw.2]⟩
  have hs_mem_U' : ∀ w ∈ Ioo (-2 * d₀) (2 * d₀), R.s_star N c + w ∈ U_s' := by
    intro w hw
    have hss := (hss_prop c hc).1
    exact ⟨by dsimp only [d₀] at hw; linarith [hss.1, hw.1, R.hδs_le, I.hδ],
           by dsimp only [d₀] at hw; linarith [hss.2, hw.2, R.hδs_le, I.hδ]⟩
  have hU_cd : ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) :=
    ((hΩ_cd.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contDiffOn
      fun w hw => ⟨hs_mem_U' w hw, hc_U'⟩).div_const (2 * Real.pi)).sub contDiffOn_const
  have hV_cd : ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) :=
    hF_cd.comp ((contDiff_const.add contDiff_id).prodMk contDiff_const).contDiffOn
      fun w hw => ⟨hs_mem_U' w hw, hc_U'⟩
  have he_map_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (2 * Real.pi * p.1, R.s_star N c + p.2, c))
      (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    ((contDiff_const.mul contDiff_fst).prodMk
      ((contDiff_const.add contDiff_snd).prodMk contDiff_const)).contDiffOn
  have hEF_cd3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      (R.X_ret N q.1 q.2.1 q.2.2 - q.1 - Ω_aut q.2.1 q.2.2,
       R.S_ret N q.1 q.2.1 q.2.2 - q.2.1 - muN N * F_aut q.2.1 q.2.2))
      (Set.univ ×ˢ (U_s' ×ˢ U_c')) := by
    have hX3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => R.X_ret N q.1 q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      contDiff_fst.comp_contDiffOn hXS_cd
    have hS3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => R.S_ret N q.1 q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      contDiff_snd.comp_contDiffOn hXS_cd
    have hΩ3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Ω_aut q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      hΩ_cd.comp contDiffOn_snd fun _ hp => hp.2
    have hF3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F_aut q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      hF_cd.comp contDiffOn_snd fun _ hp => hp.2
    exact ((hX3.sub contDiffOn_fst).sub hΩ3).prodMk
      ((hS3.sub (contDiff_fst.comp contDiff_snd).contDiffOn).sub (contDiffOn_const.mul hF3))
  have he_cd : ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    ((contDiff_fst.comp_contDiffOn hEF_cd3).comp he_map_cd
      fun p hp => ⟨trivial, hs_mem_U' p.2 hp.2, hc_U'⟩).div_const (2 * Real.pi)
  have hf_cd : ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    (contDiff_snd.comp_contDiffOn hEF_cd3).comp he_map_cd
      fun p hp => ⟨trivial, hs_mem_U' p.2 hp.2, hc_U'⟩
  -- Bounds on `iterPDeriv p q` of `e, f` via `scale2piCLM`!
  have hef_pderiv_η7 : ∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
      |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 / (2 * Real.pi) ∧
      |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 := by
    intro p q hpq u w hw
    have hw_open : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hU2_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) := isOpen_univ.prod isOpen_Ioo
    have hU3_open : IsOpen ((Set.univ : Set ℝ) ×ˢ (U_s' ×ˢ U_c')) := isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)
    let G3 : ℝ × ℝ × ℝ → ℝ × ℝ := fun z =>
      (R.X_ret N z.1 z.2.1 z.2.2 - z.1 - Ω_aut z.2.1 z.2.2,
       R.S_ret N z.1 z.2.1 z.2.2 - z.2.1 - muN N * F_aut z.2.1 z.2.2)
    let shift3 : ℝ × ℝ × ℝ := (0, R.s_star N c, c)
    have hG3_bd : ‖iteratedFDeriv ℝ (p + q) (fun r : ℝ × ℝ => G3 (scale2piCLM r + shift3)) (u, w)‖ ≤
        (2 * Real.pi) ^ (p + q) * (R.C_err_ode * (etaN N) ^ 7) := by
      have hcomp : (fun r : ℝ × ℝ => G3 (scale2piCLM r + shift3)) =
          (fun z => G3 (z + shift3)) ∘ scale2piCLM := rfl
      rw [hcomp]
      have hWshift_open : IsOpen {z : ℝ × ℝ × ℝ | z + shift3 ∈ (Set.univ : Set ℝ) ×ˢ (U_s' ×ˢ U_c')} :=
        hU3_open.preimage (continuous_id.add continuous_const)
      have hGshift_cd : ContDiffOn ℝ ∞ (fun z => G3 (z + shift3))
          {z | z + shift3 ∈ (Set.univ : Set ℝ) ×ˢ (U_s' ×ˢ U_c')} :=
        hEF_cd3.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hz => hz
      have hmem_sh : scale2piCLM (u, w) + shift3 ∈ (Set.univ : Set ℝ) ×ˢ (U_s' ×ˢ U_c') := by
        refine ⟨trivial, ?_, ?_⟩
        · dsimp only [scale2piCLM, shift3]; simpa [add_comm] using hs_mem_U' w hw_open
        · dsimp only [scale2piCLM, shift3]; simpa using hc_U'
      have h1 := norm_iteratedFDeriv_comp_clm_mul scale2piCLM hWshift_open hGshift_cd
        (x := (u, w)) hmem_sh (p + q)
      rw [iteratedFDeriv_comp_add_right] at h1
      have h2 := hef_bd (p + q) (by omega) (scale2piCLM (u, w) + shift3) hmem_sh
      have h3 : ‖scale2piCLM‖ ^ (p + q) ≤ (2 * Real.pi) ^ (p + q) :=
        pow_le_pow_left₀ (norm_nonneg _) norm_scale2piCLM_le (p + q)
      calc _ ≤ (R.C_err_ode * (etaN N) ^ 7) * (2 * Real.pi) ^ (p + q) :=
            h1.trans (mul_le_mul h2 h3 (pow_nonneg (norm_nonneg _) _) (mul_nonneg R.hCerr_ode.le (pow_nonneg hη_pos.le 7)))
        _ = (2 * Real.pi) ^ (p + q) * (R.C_err_ode * (etaN N) ^ 7) := by ring
    have hcd_pair : ContDiffAt ℝ ∞ (fun r : ℝ × ℝ => G3 (scale2piCLM r + shift3)) (u, w) :=
      (((contDiffOn_const (c := 2 * Real.pi)).mul he_cd).prodMk hf_cd).contDiffAt (hU2_open.mem_nhds ⟨trivial, hw_open⟩) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => by
          ext
          · simp only [G3, scale2piCLM, shift3, Function.uncurry, e,
              LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Prod.fst_add, Prod.snd_add, add_zero, zero_add, add_comm]
            field_simp [h2pi_pos.ne']
          · simp only [G3, scale2piCLM, shift3, Function.uncurry, f,
              LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
              Prod.fst_add, Prod.snd_add, add_zero, zero_add, add_comm])
    constructor
    · have he1 := abs_iterPDeriv_le_norm_iteratedFDeriv hU2_open he_cd p q (r := (u, w)) ⟨trivial, hw_open⟩
      have he_eq : Function.uncurry e = (2 * Real.pi)⁻¹ • (fun r : ℝ × ℝ => (G3 (scale2piCLM r + shift3)).1) := by
        funext r; simp only [Function.uncurry, e, G3, scale2piCLM, shift3, Pi.smul_apply, smul_eq_mul,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.fst_add, Prod.snd_add, add_zero, zero_add, add_comm]; ring
      have hfst_cd : ContDiffAt ℝ (p + q) (fun r : ℝ × ℝ => (G3 (scale2piCLM r + shift3)).1) (u, w) :=
        (contDiffAt_fst.comp (u, w) hcd_pair).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [he_eq, iteratedFDeriv_const_smul_apply hfst_cd,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h2pi_pos)] at he1
      have hfst := norm_iteratedFDeriv_fst_le hcd_pair (p + q)
      calc |iterPDeriv p q (Function.uncurry e) (u, w)|
          ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ (p + q) * (R.C_err_ode * (etaN N) ^ 7)) := by
            rw [he_eq]; exact he1.trans (mul_le_mul_of_nonneg_left (hfst.trans hG3_bd) (by positivity))
        _ = (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 / (2 * Real.pi) := by ring
    · have hf1 := abs_iterPDeriv_le_norm_iteratedFDeriv hU2_open hf_cd p q (r := (u, w)) ⟨trivial, hw_open⟩
      have hf_eq : Function.uncurry f = fun r => (G3 (scale2piCLM r + shift3)).2 := by
        funext r; simp only [Function.uncurry, f, G3, scale2piCLM, shift3,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          Prod.fst_add, Prod.snd_add, add_zero, zero_add, add_comm]
      rw [hf_eq] at hf1
      have hsnd := norm_iteratedFDeriv_snd_le hcd_pair (p + q)
      have hf_le : |iterPDeriv p q (Function.uncurry f) (u, w)| ≤
          (2 * Real.pi) ^ (p + q) * (R.C_err_ode * (etaN N) ^ 7) := by
        rw [hf_eq]; exact hf1.trans (hsnd.trans hG3_bd)
      exact hf_le.trans (le_of_eq (by ring))
  -- Bounds on `iteratedDeriv k` of `U` and `V` for `k ≤ 49`!
  have hUV_bd : ∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀, |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀ := by
    intro k hk w hw
    have hw_open : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsw : R.s_star N c + w ∈ U_s' := hs_mem_U' w hw_open
    constructor
    · -- `U w = (s_star + w) + (Ω_aut (s_star + w) c - 2π (2N + s_star + w)) / (2π)`!
      let ΔΩ : ℝ → ℝ → ℝ := fun s c' => Ω_aut s c' - 2 * Real.pi * (2 * (N : ℝ) + s)
      have hΔΩ_cd : ContDiffOn ℝ ∞ (Function.uncurry ΔΩ) (U_s' ×ˢ U_c') :=
        hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
      have hΔΩ_k : |iteratedDeriv k (fun s => ΔΩ s c) (R.s_star N c + w)| ≤ R.C_Ω * (muN N + (etaN N) ^ 2) :=
        (abs_iteratedDeriv_slice1_le isOpen_Ioo isOpen_Ioo hΔΩ_cd hsw hc_U' k).trans
          (hFΩ_bd k (by omega) (R.s_star N c + w, c) ⟨hsw, hc_U'⟩).2.1
      have hU_split : U = fun t => (R.s_star N c + t) + (2 * Real.pi)⁻¹ * ΔΩ (R.s_star N c + t) c := by
        funext t; dsimp only [U, ΔΩ]; field_simp [h2pi_pos.ne']; ring
      have hΔΩ_at : ContDiffAt ℝ k (fun t => ΔΩ (R.s_star N c + t) c) w :=
        (((hΔΩ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hsw, hc_U'⟩)).comp w
          ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const)).of_le (WithTop.coe_le_coe.mpr le_top))
      have hshift_Δ : iteratedDeriv k (fun t => ΔΩ (R.s_star N c + t) c) w =
          iteratedDeriv k (fun s => ΔΩ s c) (R.s_star N c + w) := by
        simpa [add_comm] using congrFun (iteratedDeriv_comp_add_const k (fun s => ΔΩ s c) (R.s_star N c)) w
      have hlin_bd : |iteratedDeriv k (fun t : ℝ => R.s_star N c + t) w| ≤ 2 := by
        rcases k with _ | k
        · rw [iteratedDeriv_zero]
          have hmem := hs_mem_box w hw
          have h1 : 0 < R.s_star N c + w := by linarith [hmem.1, R.hδs_le, I.hs₀_lo, I.hδ]
          have h2 : R.s_star N c + w < 1 := by linarith [hmem.2, R.hδs_le, I.hs₀_hi, I.hδ]
          rw [abs_of_pos h1]; linarith
        · rcases k with _ | k
          · rw [iteratedDeriv_one]
            have hd : HasDerivAt (fun t : ℝ => R.s_star N c + t) 1 w := by
              simpa using (hasDerivAt_id w).const_add (R.s_star N c)
            rw [hd.deriv]; norm_num
          · rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have hd : deriv (fun t : ℝ => R.s_star N c + t) = fun _ => 1 := funext fun t => by
              simpa using ((hasDerivAt_id t).const_add (R.s_star N c)).deriv
            rw [hd, deriv_const', show (fun _ : ℝ => (0 : ℝ)) = (0 : ℝ → ℝ) from rfl,
              iteratedDeriv_const_zero, abs_zero]; norm_num
      have hlin_at : ContDiffAt ℝ k (fun t : ℝ => R.s_star N c + t) w :=
        contDiffAt_const.add contDiffAt_id
      have hmul_id : ∀ (n : ℕ) (x : ℝ),
          iteratedDeriv n (fun t => (2 * Real.pi)⁻¹ * ΔΩ (R.s_star N c + t) c) x =
          (2 * Real.pi)⁻¹ * iteratedDeriv n (fun t => ΔΩ (R.s_star N c + t) c) x := by
        intro n; induction n with
        | zero => intro x; simp [iteratedDeriv_zero]
        | succ n ihn =>
          intro x; rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hf : iteratedDeriv n (fun t => (2 * Real.pi)⁻¹ * ΔΩ (R.s_star N c + t) c) =
              fun t => (2 * Real.pi)⁻¹ * iteratedDeriv n (fun t => ΔΩ (R.s_star N c + t) c) t := funext ihn
          rw [hf, deriv_const_mul_field]
      rw [hU_split, iteratedDeriv_fun_add hlin_at (contDiffAt_const.mul hΔΩ_at), hmul_id, hshift_Δ]
      have htri := abs_add_le (iteratedDeriv k (fun t => R.s_star N c + t) w)
        ((2 * Real.pi)⁻¹ * iteratedDeriv k (fun s => ΔΩ s c) (R.s_star N c + w))
      have h2pi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
      have hμ_η : muN N + (etaN N) ^ 2 ≤ 2 := by nlinarith [hμ1, hη1, hη_pos]
      have hterm2 : |(2 * Real.pi)⁻¹ * iteratedDeriv k (fun s => ΔΩ s c) (R.s_star N c + w)| ≤ R.C_Ω := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)]
        have h2pi_inv2 : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by
          rw [inv_mul_eq_div, div_le_one h2pi_pos]; linarith [Real.pi_gt_three]
        calc _ ≤ (2 * Real.pi)⁻¹ * (R.C_Ω * (muN N + (etaN N) ^ 2)) :=
              mul_le_mul_of_nonneg_left hΔΩ_k (by positivity)
          _ ≤ (2 * Real.pi)⁻¹ * (R.C_Ω * 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_η R.hCΩ.le) (by positivity)
          _ = ((2 * Real.pi)⁻¹ * 2) * R.C_Ω := by ring
          _ ≤ 1 * R.C_Ω := mul_le_mul_of_nonneg_right h2pi_inv2 R.hCΩ.le
          _ = R.C_Ω := one_mul _
      have hle_U : 2 + R.C_Ω ≤ C_U_bd := by dsimp only [C_U_bd]; linarith
      linarith only [htri, hlin_bd, hterm2, hle_U, hC₀_ge_U]
    · have hshift_V : iteratedDeriv k V w = iteratedDeriv k (fun s => F_aut s c) (R.s_star N c + w) := by
        simpa [V, add_comm] using congrFun (iteratedDeriv_comp_add_const k (fun s => F_aut s c) (R.s_star N c)) w
      rw [hshift_V]
      exact ((abs_iteratedDeriv_slice1_le isOpen_Ioo isOpen_Ioo hF_cd hsw hc_U' k).trans
        (hFΩ_bd k (by omega) (R.s_star N c + w, c) ⟨hsw, hc_U'⟩).2.2).trans hC₀_ge_F
  -- Derivative bounds for `StripMap (-d₀) d₀`!
  have hV_deriv : ∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀ ∧ -(2 * R.b_hi) ≤ deriv V w := by
    intro w hw
    have hsh : deriv V w = deriv (fun s => F_aut s c) (R.s_star N c + w) := by
      simpa [V, iteratedDeriv_one, add_comm] using congrFun (iteratedDeriv_comp_add_const 1 (fun s => F_aut s c) (R.s_star N c)) w
    rw [hsh]
    exact hF_ds c hc (R.s_star N c + w) (hs_mem_box w hw)
  have hU'_bd : ∀ w ∈ Icc (-d₀) d₀, |deriv U w| ≤ C_X - 1 := by
    intro w hw
    have hw_open : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsw : R.s_star N c + w ∈ U_s' := hs_mem_U' w hw_open
    let ΔΩ : ℝ → ℝ → ℝ := fun s c' => Ω_aut s c' - 2 * Real.pi * (2 * (N : ℝ) + s)
    have hΔΩ_cd : ContDiffOn ℝ ∞ (Function.uncurry ΔΩ) (U_s' ×ˢ U_c') :=
      hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
    have hΔΩ_1 : |deriv (fun s => ΔΩ s c) (R.s_star N c + w)| ≤ R.C_Ω * (muN N + (etaN N) ^ 2) := by
      simpa [iteratedDeriv_one] using
        (abs_iteratedDeriv_slice1_le isOpen_Ioo isOpen_Ioo hΔΩ_cd hsw hc_U' 1).trans
          (hFΩ_bd 1 (by omega) (R.s_star N c + w, c) ⟨hsw, hc_U'⟩).2.1
    have hU_split : U = fun t => (R.s_star N c + t) + (2 * Real.pi)⁻¹ * ΔΩ (R.s_star N c + t) c := by
      funext t; dsimp only [U, ΔΩ]; field_simp [h2pi_pos.ne']; ring
    have hdΔ : HasDerivAt (fun t => ΔΩ (R.s_star N c + t) c) (deriv (fun s => ΔΩ s c) (R.s_star N c + w)) w := by
      have h1 : HasDerivAt (fun s => ΔΩ s c) (deriv (fun s => ΔΩ s c) (R.s_star N c + w)) (R.s_star N c + w) :=
        (((hΔΩ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hsw, hc_U'⟩)).comp (R.s_star N c + w)
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun t => R.s_star N c + t) 1 w := by
        simpa using (hasDerivAt_id w).const_add (R.s_star N c)
      have hcomp := h1.comp w h2
      simpa [Function.comp_def, mul_one] using hcomp
    have hdU : HasDerivAt U (1 + (2 * Real.pi)⁻¹ * deriv (fun s => ΔΩ s c) (R.s_star N c + w)) w := by
      rw [hU_split]
      have hlin : HasDerivAt (fun t => R.s_star N c + t) 1 w := by
        simpa using (hasDerivAt_id w).const_add (R.s_star N c)
      exact hlin.add (hdΔ.const_mul (2 * Real.pi)⁻¹)
    rw [hdU.deriv]
    have hμ_η : muN N + (etaN N) ^ 2 ≤ 2 := by nlinarith [hμ1, hη1, hη_pos]
    have h2pi_inv2 : (2 * Real.pi)⁻¹ * 2 ≤ 1 := by
      rw [inv_mul_eq_div, div_le_one h2pi_pos]; linarith [Real.pi_gt_three]
    have htri := abs_add_le (1 : ℝ) ((2 * Real.pi)⁻¹ * deriv (fun s => ΔΩ s c) (R.s_star N c + w))
    rw [abs_one, abs_mul, abs_of_pos (inv_pos.mpr h2pi_pos)] at htri
    have h2 : (2 * Real.pi)⁻¹ * |deriv (fun s => ΔΩ s c) (R.s_star N c + w)| ≤ R.C_Ω := by
      calc _ ≤ (2 * Real.pi)⁻¹ * (R.C_Ω * (muN N + (etaN N) ^ 2)) :=
            mul_le_mul_of_nonneg_left hΔΩ_1 (by positivity)
        _ ≤ (2 * Real.pi)⁻¹ * (R.C_Ω * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_η R.hCΩ.le) (by positivity)
        _ = ((2 * Real.pi)⁻¹ * 2) * R.C_Ω := by ring
        _ ≤ 1 * R.C_Ω := mul_le_mul_of_nonneg_right h2pi_inv2 R.hCΩ.le
        _ = R.C_Ω := one_mul _
    dsimp only [C_X]; linarith
  -- Construct the `StripMap (-d₀) d₀`!
  let ε_x : ℝ := 2 * Real.pi * R.C_err_ode * (etaN N) ^ 7
  let κ : ℝ := 1 - (R.b_lo / 3) * muN N
  let L : ℝ := (muN N) ^ 2
  have hεx_nn : 0 ≤ ε_x :=
    mul_nonneg (mul_nonneg (by positivity) R.hCerr_ode.le) (pow_nonneg hη_pos.le 7)
  have hκ_nn : 0 ≤ κ := by
    have hblo_hi : R.b_lo ≤ R.b_hi := R.hbhi_ge
    dsimp only [κ]; nlinarith [h6, hμ_pos]
  have hS_mem : ∀ u, ∀ w ∈ Icc (-d₀) d₀, w + muN N * V w + f u w ∈ Icc (-d₀) d₀ := by
    intro u w hw
    have hV0 : V 0 = 0 := by dsimp only [V]; rw [add_zero]; exact (hss_prop c hc).2
    have hf0 : |f u w| ≤ R.C_err_ode * (etaN N) ^ 7 := by
      simpa [iterPDeriv_zero_zero, pow_zero, one_mul] using (hef_pderiv_η7 0 0 (by omega) u w hw).2
    have hV0_bd : |V w| ≤ R.C_F_bd := by
      have h1 := (hUV_bd 0 (by omega) w hw).2
      rw [iteratedDeriv_zero] at h1
      have hsh : V w = F_aut (R.s_star N c + w) c := rfl
      have h2 := abs_iteratedDeriv_slice1_le isOpen_Ioo isOpen_Ioo hF_cd
        (hs_mem_U' w ⟨by linarith [hw.1], by linarith [hw.2]⟩) hc_U' 0
      rw [iteratedDeriv_zero] at h2
      exact h2.trans (hFΩ_bd 0 (by omega) (R.s_star N c + w, c)
        ⟨hs_mem_U' w ⟨by linarith [hw.1], by linarith [hw.2]⟩, hc_U'⟩).2.2
    have hV_mvt : ∀ a b, a ∈ Icc (-d₀) d₀ → b ∈ Icc (-d₀) d₀ → a ≤ b →
        -(2 * R.b_hi) * (b - a) ≤ V b - V a ∧ V b - V a ≤ -b₀ * (b - a) := by
      intro a b ha hb hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope V hlt
          (hV_cd.continuousOn.mono fun x hx => ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩)
          (fun x hx => (hV_cd.contDiffAt (isOpen_Ioo.mem_nhds
            ⟨by linarith [hx.1, ha.1], by linarith [hx.2, hb.2]⟩)).differentiableAt (by simp) |>.differentiableWithinAt)
        have hξ_mem : ξ ∈ Icc (-d₀) d₀ := ⟨by linarith [hξ.1, ha.1], by linarith [hξ.2, hb.2]⟩
        have hd := hV_deriv ξ hξ_mem
        have heq : V b - V a = deriv V ξ * (b - a) := by
          rw [hslope, div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        rw [heq]; constructor <;> nlinarith [sub_pos.mpr hlt]
    have h0_mem : (0 : ℝ) ∈ Icc (-d₀) d₀ := ⟨by linarith, by linarith⟩
    have h7a' : R.C_err_ode * (etaN N) ^ 7 ≤ muN N * ((R.b_lo / 6) * (d₀ / 2)) := by
      rw [show muN N * ((R.b_lo / 6) * (d₀ / 2)) = (R.b_lo / 6) * muN N * (d₀ / 2) by ring]
      exact h7a
    have hpos_m : 0 ≤ muN N * ((R.b_lo / 6) * (d₀ / 2)) :=
      mul_nonneg hμ_pos.le (mul_nonneg (by linarith [R.hblo_pos]) (by linarith [hd₀_pos]))
    have h3m : muN N * ((R.b_lo / 2) * (d₀ / 2)) = 3 * (muN N * ((R.b_lo / 6) * (d₀ / 2))) := by ring
    constructor
    · by_cases hw_neg : w ≤ -d₀ / 2
      · have h1 := (hV_mvt w 0 hw h0_mem (by linarith)).2
        rw [hV0, zero_sub] at h1
        have hV_pos : (R.b_lo / 2) * (d₀ / 2) ≤ V w := by
          have hblo_eq : b₀ = R.b_lo / 2 := rfl
          rw [← hblo_eq]; nlinarith only [h1, hw_neg, hb₀_pos]
        have hmul : muN N * ((R.b_lo / 2) * (d₀ / 2)) ≤ muN N * V w :=
          mul_le_mul_of_nonneg_left hV_pos hμ_pos.le
        have hf_lo := (abs_le.mp hf0).1
        linarith only [hw.1, hmul, hf_lo, h7a', hpos_m, h3m]
      · have h1 := (abs_le.mp hV0_bd).1
        have h2 := (abs_le.mp hf0).1
        have hmul : muN N * (-R.C_F_bd) ≤ muN N * V w :=
          mul_le_mul_of_nonneg_left h1 hμ_pos.le
        have hrew : muN N * (-R.C_F_bd) = -(R.C_F_bd * muN N) := by ring
        linarith only [hw_neg, hmul, hrew, h2, h8]
    · by_cases hw_pos : d₀ / 2 ≤ w
      · have h1 := (hV_mvt 0 w h0_mem hw (by linarith)).2
        rw [hV0, sub_zero] at h1
        have hV_neg : V w ≤ -(R.b_lo / 2) * (d₀ / 2) := by
          have hblo_eq : b₀ = R.b_lo / 2 := rfl
          rw [← hblo_eq]; nlinarith only [h1, hw_pos, hb₀_pos]
        have hmul : muN N * V w ≤ muN N * (-(R.b_lo / 2) * (d₀ / 2)) :=
          mul_le_mul_of_nonneg_left hV_neg hμ_pos.le
        have hneg3 : muN N * (-(R.b_lo / 2) * (d₀ / 2)) = -3 * (muN N * ((R.b_lo / 6) * (d₀ / 2))) := by ring
        have hf_hi := (abs_le.mp hf0).2
        linarith only [hw.2, hmul, hneg3, hf_hi, h7a', hpos_m]
      · have h1 := (abs_le.mp hV0_bd).2
        have h2 := (abs_le.mp hf0).2
        have hmul : muN N * V w ≤ muN N * R.C_F_bd :=
          mul_le_mul_of_nonneg_left h1 hμ_pos.le
        have hrew : muN N * R.C_F_bd = R.C_F_bd * muN N := by ring
        linarith only [hw_pos, hmul, hrew, h2, h8]
  have hX_u_lip : ∀ u₁ u₂, ∀ w ∈ Icc (-d₀) d₀,
      |((u₂ + U w + e u₂ w) - (u₁ + U w + e u₁ w)) - (u₂ - u₁)| ≤ ε_x * |u₂ - u₁| := by
    intro u₁ u₂ w hw
    have heq : (u₂ + U w + e u₂ w) - (u₁ + U w + e u₁ w) - (u₂ - u₁) = e u₂ w - e u₁ w := by ring
    rw [heq]
    have hw_open : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => e u w) (s := Set.univ) (C := ε_x)
      (fun u _ => ((he_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_open⟩)).comp u
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
      (fun u _ => by
        rw [Real.norm_eq_abs]
        have h1 := (hef_pderiv_η7 1 0 (by omega) u w hw).1
        have h2 : iterPDeriv 1 0 (Function.uncurry e) (u, w) = deriv (fun v => e v w) u := rfl
        have hsimp : (2 * Real.pi) ^ (1 + 0) * R.C_err_ode * (etaN N) ^ 7 / (2 * Real.pi) =
            R.C_err_ode * (etaN N) ^ 7 := by rw [add_zero, pow_one]; field_simp [h2pi_pos.ne']
        rw [h2, hsimp] at h1
        have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        dsimp only [ε_x]
        have hnn : 0 ≤ R.C_err_ode * (etaN N) ^ 7 := mul_nonneg R.hCerr_ode.le (pow_nonneg hη_pos.le 7)
        calc |deriv (fun v => e v w) u| ≤ 1 * (R.C_err_ode * (etaN N) ^ 7) := by rw [one_mul]; exact h1
          _ ≤ (2 * Real.pi) * (R.C_err_ode * (etaN N) ^ 7) := mul_le_mul_of_nonneg_right h2pi_ge1 hnn
          _ = 2 * Real.pi * R.C_err_ode * (etaN N) ^ 7 := by ring)
      convex_univ (Set.mem_univ u₁) (Set.mem_univ u₂)
    simpa [Real.norm_eq_abs] using hmvt
  have hX_s_lip : ∀ u, ∀ w₁ ∈ Icc (-d₀) d₀, ∀ w₂ ∈ Icc (-d₀) d₀,
      |(u + U w₂ + e u w₂) - (u + U w₁ + e u w₁)| ≤ C_X * |w₂ - w₁| := by
    intro u w₁ hw₁ w₂ hw₂
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => u + U w + e u w)
      (s := Icc (-d₀) d₀) (C := C_X)
      (fun w hw => by
        have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hdU := (hU_cd.contDiffAt (isOpen_Ioo.mem_nhds hw_o)).differentiableAt (by simp)
        have hde : DifferentiableAt ℝ (fun t => e u t) w :=
          ((he_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_o⟩)).comp w
            ((contDiffAt_const (c := u)).prodMk contDiffAt_id)).differentiableAt (by simp)
        exact ((differentiableAt_const u).add hdU).add hde)
      (fun w hw => by
        have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hdU := (hU_cd.contDiffAt (isOpen_Ioo.mem_nhds hw_o)).differentiableAt (by simp)
        have hde : DifferentiableAt ℝ (fun t => e u t) w :=
          ((he_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_o⟩)).comp w
            ((contDiffAt_const (c := u)).prodMk contDiffAt_id)).differentiableAt (by simp)
        have hd : HasDerivAt (fun t => u + U t + e u t) (deriv U w + deriv (fun t => e u t) w) w :=
          (hdU.hasDerivAt.const_add u).add hde.hasDerivAt
        rw [Real.norm_eq_abs, hd.deriv]
        have h1 := hU'_bd w hw
        have h2 := (hef_pderiv_η7 0 1 (by omega) u w hw).1
        have h3 : iterPDeriv 0 1 (Function.uncurry e) (u, w) = deriv (fun t => e u t) w := rfl
        have hsimp : (2 * Real.pi) ^ (0 + 1) * R.C_err_ode * (etaN N) ^ 7 / (2 * Real.pi) =
            R.C_err_ode * (etaN N) ^ 7 := by rw [zero_add, pow_one]; field_simp [h2pi_pos.ne']
        rw [h3, hsimp] at h2
        have h4' : R.C_err_ode * (etaN N) ^ 7 ≤ 1 := by
          have hnn : 0 ≤ R.C_err_ode * (etaN N) ^ 7 := mul_nonneg R.hCerr_ode.le (pow_nonneg hη_pos.le 7)
          have hlt : (2 * Real.pi * R.C_err_ode) * (etaN N) ^ 7 < 1 / 2 := by
            nlinarith [h4, hCX_pos, sq_nonneg (muN N)]
          nlinarith [Real.pi_gt_three, hnn, hlt]
        exact (abs_add_le _ _).trans (by linarith))
      (convex_Icc (-d₀) d₀) hw₁ hw₂
    simpa [Real.norm_eq_abs] using hmvt
  have hS_u_lip : ∀ u₁ u₂, ∀ w ∈ Icc (-d₀) d₀,
      |(w + muN N * V w + f u₂ w) - (w + muN N * V w + f u₁ w)| ≤ ε_x * |u₂ - u₁| := by
    intro u₁ u₂ w hw
    have heq : (w + muN N * V w + f u₂ w) - (w + muN N * V w + f u₁ w) = f u₂ w - f u₁ w := by ring
    rw [heq]
    have hw_open : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => f u w) (s := Set.univ) (C := ε_x)
      (fun u _ => ((hf_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_open⟩)).comp u
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
      (fun u _ => by
        rw [Real.norm_eq_abs]
        have h1 := (hef_pderiv_η7 1 0 (by omega) u w hw).2
        have h2 : iterPDeriv 1 0 (Function.uncurry f) (u, w) = deriv (fun v => f v w) u := rfl
        rw [h2, pow_one] at h1
        exact h1)
      convex_univ (Set.mem_univ u₁) (Set.mem_univ u₂)
    simpa [Real.norm_eq_abs] using hmvt
  have hS_s_lip : ∀ u, ∀ w₁ ∈ Icc (-d₀) d₀, ∀ w₂ ∈ Icc (-d₀) d₀,
      |(w₂ + muN N * V w₂ + f u w₂) - (w₁ + muN N * V w₁ + f u w₁)| ≤ κ * |w₂ - w₁| := by
    intro u w₁ hw₁ w₂ hw₂
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => w + muN N * V w + f u w)
      (s := Icc (-d₀) d₀) (C := κ)
      (fun w hw => by
        have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hdV := (hV_cd.contDiffAt (isOpen_Ioo.mem_nhds hw_o)).differentiableAt (by simp)
        have hdf : DifferentiableAt ℝ (fun t => f u t) w :=
          ((hf_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_o⟩)).comp w
            ((contDiffAt_const (c := u)).prodMk contDiffAt_id)).differentiableAt (by simp)
        exact (differentiableAt_id.add (hdV.const_mul (muN N))).add hdf)
      (fun w hw => by
        have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hdV := (hV_cd.contDiffAt (isOpen_Ioo.mem_nhds hw_o)).differentiableAt (by simp)
        have hdf : DifferentiableAt ℝ (fun t => f u t) w :=
          ((hf_cd.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hw_o⟩)).comp w
            ((contDiffAt_const (c := u)).prodMk contDiffAt_id)).differentiableAt (by simp)
        have hd : HasDerivAt (fun t => t + muN N * V t + f u t)
            (1 + muN N * deriv V w + deriv (fun t => f u t) w) w :=
          ((hasDerivAt_id w).add (hdV.hasDerivAt.const_mul (muN N))).add hdf.hasDerivAt
        rw [Real.norm_eq_abs, hd.deriv]
        have hVd := hV_deriv w hw
        have hfd := (hef_pderiv_η7 0 1 (by omega) u w hw).2
        have hfd_eq : iterPDeriv 0 1 (Function.uncurry f) (u, w) = deriv (fun t => f u t) w := rfl
        rw [hfd_eq, zero_add, pow_one] at hfd
        have hfd_bd : |deriv (fun t => f u t) w| ≤ (R.b_lo / 6) * muN N := by
          have h2pi_η : 2 * Real.pi * R.C_err_ode * (etaN N) ^ 7 ≤ (R.b_lo / 6) * muN N := by
            have hη_eq : (etaN N) ^ 7 = (2 * (N : ℝ))⁻¹ * (muN N) ^ 3 := by
              unfold etaN muN; ring
            rw [hη_eq]
            have hρ_le : (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ ≤ R.b_lo / 3 := by
              have hnn1 : 0 ≤ (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (muN N) ^ 2 :=
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) R.hCerr_ode.le) (by positivity)) (sq_nonneg _)
              have hnn2 : 0 ≤ C_X * muN N := mul_nonneg hCX_pos.le hμ_pos.le
              nlinarith [h5, hnn1, hnn2]
            have hμ2_le : (muN N) ^ 2 ≤ 1 / 2 := by
              unfold muN
              have h2 : (2 * (N : ℝ))⁻¹ ≤ 1 / 2 := rho_le_inv_twoN hN1
              have h3 : ((2 * (N : ℝ))⁻¹) ^ 30 ≤ (1 / 2 : ℝ) ^ 30 := pow_le_pow_left₀ (by positivity) h2 30
              have h4 : (1 / 2 : ℝ) ^ 30 ≤ 1 / 2 := by norm_num
              have hnn : 0 ≤ ((2 * (N : ℝ))⁻¹) ^ 30 := by positivity
              nlinarith
            calc 2 * Real.pi * R.C_err_ode * ((2 * (N : ℝ))⁻¹ * (muN N) ^ 3)
                = ((2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹) * (muN N) ^ 2 * muN N := by ring
              _ ≤ (R.b_lo / 3) * (1 / 2) * muN N :=
                  mul_le_mul_of_nonneg_right (mul_le_mul hρ_le hμ2_le (sq_nonneg _) (by linarith [R.hblo_pos])) hμ_pos.le
              _ = (R.b_lo / 6) * muN N := by ring
          exact hfd.trans h2pi_η
        have h1 := abs_le.mp hfd_bd
        rw [abs_le]
        dsimp only [κ, b₀] at hVd ⊢
        constructor
        · have hblo_mu : R.b_lo * muN N ≤ R.b_hi * muN N :=
            mul_le_mul_of_nonneg_right R.hbhi_ge hμ_pos.le
          have hmul : muN N * (-(2 * R.b_hi)) ≤ muN N * deriv V w :=
            mul_le_mul_of_nonneg_left hVd.2 hμ_pos.le
          have hmul_eq : muN N * (-(2 * R.b_hi)) = -(2 * R.b_hi * muN N) := by ring
          have hpos_mu : 0 ≤ (R.b_lo / 6) * muN N := mul_nonneg (by linarith [R.hblo_pos]) hμ_pos.le
          linarith only [hmul, hmul_eq, h6, h1.1, hpos_mu, hblo_mu]
        · nlinarith [hVd.1, h1.2, hμ_pos])
      (convex_Icc (-d₀) d₀) hw₁ hw₂
    simpa [Real.norm_eq_abs] using hmvt
  have hδ_pos : 0 < 1 - ε_x - C_X * L := by dsimp only [ε_x, L]; linarith [h4]
  have hL_pres : ε_x + κ * L ≤ L * (1 - ε_x - C_X * L) := by
    have hη_eq : (etaN N) ^ 7 = (2 * (N : ℝ))⁻¹ * (muN N) ^ 3 := by unfold etaN muN; ring
    dsimp only [ε_x, κ, L]
    rw [hη_eq]
    have hmul := mul_le_mul_of_nonneg_right h5 (pow_nonneg hμ_pos.le 3)
    have hLHS : ((2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (1 + (muN N) ^ 2) + C_X * muN N) *
        (muN N) ^ 3 =
        2 * Real.pi * R.C_err_ode * ((2 * (N : ℝ))⁻¹ * (muN N) ^ 3) * (1 + (muN N) ^ 2) +
        C_X * (muN N) ^ 4 := by ring
    have hRHS : (R.b_lo / 3) * (muN N) ^ 3 = (muN N) ^ 2 - (1 - (R.b_lo / 3) * muN N) * (muN N) ^ 2 := by ring
    nlinarith [hmul, hLHS, hRHS]
  have hq_lt1 : κ + C_X * L < 1 := by
    dsimp only [κ, L]; nlinarith [h9, hμ_pos, R.hblo_pos]
  -- Extend `e, f` by `0` outside `Ioo (-2 * d₀) (2 * d₀)` so `X_periodic` / `S_periodic` hold for ALL `w : ℝ`!
  let e_ext : ℝ → ℝ → ℝ := fun u w => if w ∈ Ioo (-2 * d₀) (2 * d₀) then e u w else 0
  let f_ext : ℝ → ℝ → ℝ := fun u w => if w ∈ Ioo (-2 * d₀) (2 * d₀) then f u w else 0
  have he_ext_eq : ∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀), e_ext u w = e u w := fun u w hw => by
    dsimp only [e_ext]; exact if_pos hw
  have hf_ext_eq : ∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀), f_ext u w = f u w := fun u w hw => by
    dsimp only [f_ext]; exact if_pos hw
  have he_ext_cd : ContDiffOn ℝ ∞ (Function.uncurry e_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    he_cd.congr fun p hp => he_ext_eq p.1 p.2 hp.2
  have hf_ext_cd : ContDiffOn ℝ ∞ (Function.uncurry f_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    hf_cd.congr fun p hp => hf_ext_eq p.1 p.2 hp.2
  have hX_ext_per : ∀ u w, (u + 1) + U w + e_ext (u + 1) w = (u + U w + e_ext u w) + 1 := by
    intro u w
    by_cases hw : w ∈ Ioo (-2 * d₀) (2 * d₀)
    · simp only [e_ext, hw, ↓reduceIte, e]
      have hper := (hXS_per (2 * Real.pi * u) (R.s_star N c + w) (hs_mem_U' w hw) c hc_U').1
      have harg : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
      rw [harg, hper]
      field_simp [h2pi_pos.ne']; ring
    · simp only [e_ext, hw, ↓reduceIte]; ring
  have hS_ext_per : ∀ u w, w + muN N * V w + f_ext (u + 1) w = w + muN N * V w + f_ext u w := by
    intro u w
    by_cases hw : w ∈ Ioo (-2 * d₀) (2 * d₀)
    · simp only [f_ext, hw, ↓reduceIte, f]
      have hper := (hXS_per (2 * Real.pi * u) (R.s_star N c + w) (hs_mem_U' w hw) c hc_U').2
      have harg : 2 * Real.pi * (u + 1) = 2 * Real.pi * u + 2 * Real.pi := by ring
      rw [harg, hper]
    · simp only [f_ext, hw, ↓reduceIte]
  have hIcc_sub_open : ∀ w ∈ Icc (-d₀) d₀, w ∈ Ioo (-2 * d₀) (2 * d₀) := fun w hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  let M : StripMap (-d₀) d₀ :=
    { X := fun u w => u + U w + e_ext u w
      S := fun u w => w + muN N * V w + f_ext u w
      hab := by linarith
      X_periodic := hX_ext_per
      S_periodic := hS_ext_per
      S_mem := fun u w hw => by rw [hf_ext_eq u w (hIcc_sub_open w hw)]; exact hS_mem u w hw
      ε_x := ε_x
      C_X := C_X
      κ := κ
      L := L
      hε_x := hεx_nn
      hC_X := hCX_pos.le
      hκ := hκ_nn
      hL := sq_nonneg _
      X_u_lip := fun u₁ u₂ w hw => by
        rw [he_ext_eq u₁ w (hIcc_sub_open w hw), he_ext_eq u₂ w (hIcc_sub_open w hw)]
        exact hX_u_lip u₁ u₂ w hw
      X_s_lip := fun u w₁ hw₁ w₂ hw₂ => by
        rw [he_ext_eq u w₁ (hIcc_sub_open w₁ hw₁), he_ext_eq u w₂ (hIcc_sub_open w₂ hw₂)]
        exact hX_s_lip u w₁ hw₁ w₂ hw₂
      S_u_lip := fun u₁ u₂ w hw => by
        rw [hf_ext_eq u₁ w (hIcc_sub_open w hw), hf_ext_eq u₂ w (hIcc_sub_open w hw)]
        exact hS_u_lip u₁ u₂ w hw
      S_s_lip := fun u w₁ hw₁ w₂ hw₂ => by
        rw [hf_ext_eq u w₁ (hIcc_sub_open w₁ hw₁), hf_ext_eq u w₂ (hIcc_sub_open w₂ hw₂)]
        exact hS_s_lip u w₁ hw₁ w₂ hw₂
      hδ_pos := hδ_pos
      hL_pres := hL_pres
      hq_lt1 := hq_lt1 }
  have hq_bd : (M.contrRate : ℝ) ≤ 1 - (R.b_lo / 4) * muN N := by
    change κ + C_X * L ≤ 1 - (R.b_lo / 4) * muN N
    dsimp only [κ, L]; nlinarith [h9, hμ_pos]
  have hU2_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) := isOpen_univ.prod isOpen_Ioo
  have hef_ext_pderiv : ∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
      |iterPDeriv p q (Function.uncurry e_ext) (u, w)| ≤ C₀ * (muN N) ^ 3 ∧
      |iterPDeriv p q (Function.uncurry f_ext) (u, w)| ≤ C₀ * (muN N) ^ 3 := by
    intro p q hpq u w hw
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) := isOpen_univ.prod isOpen_Ioo
    have hmem : (u, w) ∈ (Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀) := ⟨trivial, hIcc_sub_open w hw⟩
    have hcongr_on : ∀ (p' q' : ℕ) (φ ψ : ℝ × ℝ → ℝ),
        Set.EqOn φ ψ ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
        Set.EqOn (iterPDeriv p' q' φ) (iterPDeriv p' q' ψ) ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
      intro p' q' φ ψ hEq
      induction p' with
      | zero =>
        induction q' with
        | zero => exact hEq
        | succ q'' ihq'' => exact pderivS_congr_on hopen ihq''
      | succ p'' ihp'' => exact pderivU_congr_on hopen ihp''
    have he_eq := hcongr_on p q (Function.uncurry e_ext) (Function.uncurry e)
      (fun r hr => he_ext_eq r.1 r.2 hr.2) (x := (u, w)) ⟨trivial, hIcc_sub_open w hw⟩
    have hf_eq := hcongr_on p q (Function.uncurry f_ext) (Function.uncurry f)
      (fun r hr => hf_ext_eq r.1 r.2 hr.2) (x := (u, w)) ⟨trivial, hIcc_sub_open w hw⟩
    rw [he_eq, hf_eq]
    have ⟨h1, h2⟩ := hef_pderiv_η7 p q hpq u w hw
    have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hpow_le : (2 * Real.pi) ^ (p + q) ≤ (2 * Real.pi) ^ 49 := pow_le_pow_right₀ h2pi_ge1 hpq
    have hdiv_le : (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 / (2 * Real.pi) ≤
        (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 :=
      div_le_self (mul_nonneg (mul_nonneg (by positivity) R.hCerr_ode.le) (pow_nonneg hη_pos.le 7)) h2pi_ge1
    have hC_le : (2 * Real.pi) ^ (p + q) * R.C_err_ode ≤ C₀ := by
      have h1' : (2 * Real.pi) ^ (p + q) * R.C_err_ode ≤ C_ef_bd := by
        dsimp only [C_ef_bd]; nlinarith [hpow_le, R.hCerr_ode]
      exact h1'.trans hC₀_ge_ef
    have hfin : (2 * Real.pi) ^ (p + q) * R.C_err_ode * (etaN N) ^ 7 ≤ C₀ * (muN N) ^ 3 :=
      mul_le_mul hC_le hη7_μ3 (pow_nonneg hη_pos.le 7) hC₀_pos.le
    exact ⟨(h1.trans hdiv_le).trans hfin, h2.trans hfin⟩
  refine ⟨M, e_ext, f_ext, rfl, hq_bd,
    fun u w hw => by
      change u + U w + e_ext u w = _
      rw [he_ext_eq u w hw]; dsimp only [U, e]; field_simp [h2pi_pos.ne']; ring,
    fun u w hw => by
      change w + muN N * V w + f_ext u w = _
      rw [hf_ext_eq u w hw]; dsimp only [V, f]; ring,
    fun u w => rfl, fun u w => rfl, hU_cd, hV_cd, (by dsimp only [V]; rw [add_zero]; exact (hss_prop c hc).2),
    fun w hw => (hV_deriv w hw).1, hUV_bd, he_ext_cd, hf_ext_cd, hef_ext_pderiv⟩


set_option maxHeartbeats 800000 in
private lemma band_T_diff (I : BandInput) (R : BandReturnData I)
    (C_48 : ℝ) (hC48_pos : 0 < C_48)
    (N : ℕ) (hN_ret : R.N_ret ≤ N)
    (c : ℝ) (hc : c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
    (c' : ℝ) (hc' : c' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
    (M₁ M₂ : StripMap (-(R.δ_s_lim / 2)) (R.δ_s_lim / 2))
    (hML₁ : M₁.L = (muN N) ^ 2)
    (hML₂ : M₂.L = (muN N) ^ 2)
    (hq₂ : (M₂.contrRate : ℝ) ≤ 1 - (R.b_lo / 4) * muN N)
    (hMX₁ : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M₁.X u w = R.X_ret N (2 * Real.pi * u) (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ))
    (hMS₁ : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M₁.S u w = R.S_ret N (2 * Real.pi * u) (R.s_star N c + w) c - R.s_star N c)
    (hMX₂ : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M₂.X u w = R.X_ret N (2 * Real.pi * u) (R.s_star N c' + w) c' / (2 * Real.pi) - 2 * (N : ℝ))
    (hMS₂ : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M₂.S u w = R.S_ret N (2 * Real.pi * u) (R.s_star N c' + w) c' - R.s_star N c')
    (hw1_bd : ∀ u, |M₁.fixedGraph.1 u| ≤ C_48 * (muN N) ^ 2)
    (y : ℝ) :
    let u_s : ℝ := (2 * |I.a_c|) / (R.b_lo / 2)
    let C_param : ℝ :=
      (4 / R.b_lo) * (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) + (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) + 1
    let C_T_lip : ℝ := (2 + R.C_Ω) * C_param + (2 + R.C_Ω) * (u_s + 1) * C_48 + R.C_err_ode * (u_s + C_param + 1) + 1
    let β : ℕ → ℝ → ℝ := fun N c'' =>
      (2 * Real.pi * (2 * (N : ℝ)) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (R.s_aut N θ (R.s_star N c'') c'' + I.Bφ N (R.s_aut N θ (R.s_star N c'') c'') c'')) / (2 * Real.pi)
    |(stripBaseLift M₂).toFun y - (stripBaseLift M₁).toFun y| ≤
      |β N c' - β N c| + C_T_lip * muN N * |c' - c| := by
  let d₀ : ℝ := R.δ_s_lim / 2
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [R.hδs_pos]
  set U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
  set U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
  set u_s : ℝ := (2 * |I.a_c|) / (R.b_lo / 2)
  have hu_s_pos : 0 < u_s := by
    have ha : 0 < |I.a_c| := abs_pos.mpr I.ha_c_ne
    have hblo := R.hblo_pos
    dsimp only [u_s]; positivity
  set C_param : ℝ :=
    (4 / R.b_lo) * (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) + (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) + 1
  set C_T_lip : ℝ := (2 + R.C_Ω) * C_param + (2 + R.C_Ω) * (u_s + 1) * C_48 + R.C_err_ode * (u_s + C_param + 1) + 1
  have hCparam_pos : 0 < C_param := by
    have := R.hblo_pos; have := R.hCF_bd; have := R.hCerr_ode; have := R.hCΩ
    dsimp only [C_param]; positivity
  have hCT_pos : 0 < C_T_lip := by
    have := R.hCΩ; have := R.hCerr_ode
    dsimp only [C_T_lip]; positivity
  let β : ℕ → ℝ → ℝ := fun N c'' =>
    (2 * Real.pi * (2 * (N : ℝ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (R.s_aut N θ (R.s_star N c'') c'' + I.Bφ N (R.s_aut N θ (R.s_star N c'') c'') c'')) / (2 * Real.pi)
  have hN1 : 1 ≤ N := by have := R.hN_ret; omega
  have hμ_pos : 0 < muN N := muN_pos hN1
  have hη_pos : 0 < etaN N := etaN_pos hN1
  have hblo0 := R.hblo_pos
  have hCF0 : 0 < R.C_F_bd := by linarith [R.hCF_bd]
  have hCerr0 := R.hCerr_ode
  have hCΩ0 := R.hCΩ
  have hμ1 : muN N ≤ 1 := (muN_le_etaN hN1).trans (etaN_le_one hN1)
  have hη7_μ3 : (etaN N) ^ 7 ≤ (muN N) ^ 3 := etaN_pow7_le_muN_pow3 hN1
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hF_cd, hΩ_cd, _, _, _, hFΩ_bd, hef_bd, hss_prop, _, hss_lip⟩ := R.hret_all N hN_ret
  -- Bound `M₂.S u (h₁ u) - M₁.S u (h₁ u)` and `M₂.X u (h₁ u) - M₁.X u (h₁ u)`!
  let F_aut : ℝ → ℝ → ℝ := fun s c'' => (R.s_aut N (2 * Real.pi) s c'' - s) / muN N
  let Ω_aut : ℝ → ℝ → ℝ := fun s c'' =>
    2 * Real.pi * (2 * (N : ℝ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.s_aut N θ s c'' + I.Bφ N (R.s_aut N θ s c'') c'')
  let EF3 : ℝ × ℝ × ℝ → ℝ × ℝ := fun q =>
    (R.X_ret N q.1 q.2.1 q.2.2 - q.1 - Ω_aut q.2.1 q.2.2,
     R.S_ret N q.1 q.2.1 q.2.2 - q.2.1 - muN N * F_aut q.2.1 q.2.2)
  have hEF3_cd : ContDiffOn ℝ ∞ EF3 (Set.univ ×ˢ (U_s' ×ˢ U_c')) := by
    obtain ⟨_, _, hXS_cd, _, _, _, _, _, _, _⟩ := R.hret_all N hN_ret
    have hX3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => R.X_ret N q.1 q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      contDiff_fst.comp_contDiffOn hXS_cd
    have hS3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => R.S_ret N q.1 q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      contDiff_snd.comp_contDiffOn hXS_cd
    have hΩ3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Ω_aut q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      hΩ_cd.comp contDiffOn_snd fun _ hp => hp.2
    have hF3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => F_aut q.2.1 q.2.2) (Set.univ ×ˢ (U_s' ×ˢ U_c')) :=
      hF_cd.comp contDiffOn_snd fun _ hp => hp.2
    exact ((hX3.sub contDiffOn_fst).sub hΩ3).prodMk
      ((hS3.sub (contDiff_fst.comp contDiff_snd).contDiffOn).sub (contDiffOn_const.mul hF3))
  have hss_dist : |R.s_star N c' - R.s_star N c| ≤ u_s * |c' - c| := (hss_lip c hc c' hc').2
  have hbox_U'2 : ∀ s ∈ Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim),
      ∀ c'' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁), (s, c'') ∈ U_s' ×ˢ U_c' := fun s hs c'' hc'' =>
    ⟨⟨by linarith [hs.1, R.hδs_le, I.hδ], by linarith [hs.2, R.hδs_le, I.hδ]⟩,
     ⟨by linarith [hc''.1, R.hδ₁_le, I.hδ], by linarith [hc''.2, R.hδ₁_le, I.hδ]⟩⟩
  have hconv2 : Convex ℝ (Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁)) :=
    (convex_Icc _ _).prod (convex_Icc _ _)
  have hsc_in : ∀ c'' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁), ∀ w ∈ Icc (-d₀) d₀,
      (R.s_star N c'' + w, c'') ∈ Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁) := by
    intro c'' hc'' w hw
    exact ⟨⟨by dsimp only [d₀] at hw; linarith [(hss_prop c'' hc'').1.1, hw.1],
            by dsimp only [d₀] at hw; linarith [(hss_prop c'' hc'').1.2, hw.2]⟩, hc''⟩
  -- 2D mixed-difference MVT: `|(G(s₂ + w, c₂) - G(s₂, c₂)) - (G(s₁ + w, c₁) - G(s₁, c₁))| ≤ M₂ * (|s₂-s₁|+|c₂-c₁|) * |w|`
  have hdiff_2d : ∀ (G : ℝ → ℝ → ℝ) (M₂_bd : ℝ), 0 ≤ M₂_bd →
      ContDiffOn ℝ ∞ (Function.uncurry G) (U_s' ×ˢ U_c') →
      (∀ q ∈ U_s' ×ˢ U_c', ‖iteratedFDeriv ℝ 2 (Function.uncurry G) q‖ ≤ M₂_bd) →
      ∀ w ∈ Icc (-d₀) d₀,
        |(G (R.s_star N c' + w) c' - G (R.s_star N c') c') - (G (R.s_star N c + w) c - G (R.s_star N c) c)| ≤
          M₂_bd * (u_s + 1) * |c' - c| * |w| := by
    intro G M₂_bd hM₂ hG_cd hG2 w hw
    let φ : ℝ → ℝ := fun t => (G (R.s_star N c' + t) c' - G (R.s_star N c + t) c)
    have h0 : (0 : ℝ) ∈ Icc (-d₀) d₀ := ⟨by linarith, by linarith⟩
    have hφ_eq : (G (R.s_star N c' + w) c' - G (R.s_star N c') c') -
        (G (R.s_star N c + w) c - G (R.s_star N c) c) = φ w - φ 0 := by dsimp only [φ]; simp; ring
    rw [hφ_eq]
    have hmvt := (convex_Icc (-d₀) d₀).norm_image_sub_le_of_norm_deriv_le (f := φ)
      (C := M₂_bd * (u_s + 1) * |c' - c|)
      (fun t ht => by
        have hd1 := ((hG_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          (hbox_U'2 _ (hsc_in c' hc' t ht).1 c' hc'))).comp t
          ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by simp)
        have hd2 := ((hG_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
          (hbox_U'2 _ (hsc_in c hc t ht).1 c hc))).comp t
          ((contDiffAt_const.add contDiffAt_id).prodMk contDiffAt_const)).differentiableAt (by simp)
        exact hd1.sub hd2)
      (fun t ht => by
        have hp1 : (R.s_star N c' + t, c') ∈ U_s' ×ˢ U_c' := hbox_U'2 _ (hsc_in c' hc' t ht).1 c' hc'
        have hp2 : (R.s_star N c + t, c) ∈ U_s' ×ˢ U_c' := hbox_U'2 _ (hsc_in c hc t ht).1 c hc
        have hd1 : HasDerivAt (fun τ => G (R.s_star N c' + τ) c')
            (pderivU (Function.uncurry G) (R.s_star N c' + t, c')) t := by
          have h1 := hasDerivAt_pderivU ((hG_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp1)).differentiableAt (by simp))
          have h2 : HasDerivAt (fun τ => R.s_star N c' + τ) 1 t := by simpa using (hasDerivAt_id t).const_add (R.s_star N c')
          simpa [Function.comp_def, mul_one] using h1.comp t h2
        have hd2 : HasDerivAt (fun τ => G (R.s_star N c + τ) c)
            (pderivU (Function.uncurry G) (R.s_star N c + t, c)) t := by
          have h1 := hasDerivAt_pderivU ((hG_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp2)).differentiableAt (by simp))
          have h2 : HasDerivAt (fun τ => R.s_star N c + τ) 1 t := by simpa using (hasDerivAt_id t).const_add (R.s_star N c)
          simpa [Function.comp_def, mul_one] using h1.comp t h2
        have hd_sub : HasDerivAt (fun τ => G (R.s_star N c' + τ) c' - G (R.s_star N c + τ) c)
            (pderivU (Function.uncurry G) (R.s_star N c' + t, c') -
             pderivU (Function.uncurry G) (R.s_star N c + t, c)) t := hd1.sub hd2
        dsimp only [φ]
        rw [Real.norm_eq_abs, hd_sub.deriv]
        have hpU_cd : ContDiffOn ℝ ∞ (pderivU (Function.uncurry G)) (U_s' ×ˢ U_c') :=
          contDiffOn_pderivU (isOpen_Ioo.prod isOpen_Ioo) hG_cd
        have hmvt2 := Convex.norm_image_sub_le_of_norm_fderiv_le
          (f := pderivU (Function.uncurry G))
          (s := Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
          (C := M₂_bd)
          (fun q hq => (hpU_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
            (hbox_U'2 q.1 hq.1 q.2 hq.2))).differentiableAt (by simp))
          (fun q hq => by
            have hq' := hbox_U'2 q.1 hq.1 q.2 hq.2
            have hfd_eq : ∀ z ∈ U_s' ×ˢ U_c', pderivU (Function.uncurry G) z = fderiv ℝ (Function.uncurry G) z (1, 0) :=
              fun z hz => pderivU_eq_fderiv ((hG_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)).differentiableAt (by simp))
            have hev : pderivU (Function.uncurry G) =ᶠ[𝓝 q] (fun z => fderiv ℝ (Function.uncurry G) z (1, 0)) := by
              filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq'] with z hz; exact hfd_eq z hz
            rw [hev.fderiv_eq]
            have hfd_G := (hG_cd.fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) (m := 1) (by simp)).contDiffAt
              ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq') |>.differentiableAt (by simp)
            have hclm := hfd_G.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) q)
            rw [hclm.fderiv]
            refine ContinuousLinearMap.opNorm_le_bound _ hM₂ fun v => ?_
            change ‖fderiv ℝ (Function.uncurry G) q 0 +
              fderiv ℝ (fderiv ℝ (Function.uncurry G)) q v (1, 0)‖ ≤ _
            rw [map_zero, zero_add]
            have h1 := (fderiv ℝ (fderiv ℝ (Function.uncurry G)) q v).le_opNorm (1, 0)
            have h2 := (fderiv ℝ (fderiv ℝ (Function.uncurry G)) q).le_opNorm v
            have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
            rw [h10, mul_one] at h1
            have h2le : ‖fderiv ℝ (fderiv ℝ (Function.uncurry G)) q‖ ≤
                ‖iteratedFDeriv ℝ 2 (Function.uncurry G) q‖ := by
              rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
                LinearIsometryEquiv.norm_map]
              let L := (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
              have heq_f : fderiv ℝ (Function.uncurry G) = L ∘ iteratedFDeriv ℝ 1 (Function.uncurry G) := by
                funext z
                exact ContinuousLinearMap.ext fun u => by
                  change fderiv ℝ (Function.uncurry G) z u =
                    (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ) (iteratedFDeriv ℝ 1 (Function.uncurry G) z) u
                  simp [iteratedFDeriv_one_apply]
              have hfd_1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (Function.uncurry G)) q :=
                ((contDiffOn_iteratedFDeriv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) hG_cd 1).contDiffAt
                  ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq')).differentiableAt (by simp)
              rw [heq_f, (L.hasFDerivAt.comp q hfd_1.hasFDerivAt).fderiv]
              exact ContinuousLinearMap.opNorm_le_bound _
                (norm_nonneg (fderiv ℝ (iteratedFDeriv ℝ 1 (Function.uncurry G)) q)) fun u => by
                change ‖(continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) ℝ)
                  (fderiv ℝ (iteratedFDeriv ℝ 1 (Function.uncurry G)) q u)‖ ≤ _
                rw [LinearIsometryEquiv.norm_map]
                exact ContinuousLinearMap.le_opNorm _ u
            exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (h2le.trans (hG2 q hq')) (norm_nonneg v)))
          hconv2 (x := (R.s_star N c + t, c)) (y := (R.s_star N c' + t, c'))
          (hsc_in c hc t ht) (hsc_in c' hc' t ht)
        rw [Real.norm_eq_abs] at hmvt2
        have hnd : ‖(R.s_star N c' + t, c') - (R.s_star N c + t, c)‖ ≤ (u_s + 1) * |c' - c| := by
          rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
          have : R.s_star N c' + t - (R.s_star N c + t) = R.s_star N c' - R.s_star N c := by ring
          rw [this]
          exact max_le (hss_dist.trans (by nlinarith [abs_nonneg (c' - c)]))
            (by nlinarith [hu_s_pos, abs_nonneg (c' - c)])
        calc _ ≤ M₂_bd * ((u_s + 1) * |c' - c|) := hmvt2.trans (mul_le_mul_of_nonneg_left hnd hM₂)
          _ = M₂_bd * (u_s + 1) * |c' - c| := by ring)
      h0 hw
    simpa [Real.norm_eq_abs, sub_zero] using hmvt
  -- MVT for `EF3` in `(s, c)` at fixed `x = 2π u`!
  have hEF3_mvt : ∀ u, ∀ s₁ ∈ Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim),
      ∀ s₂ ∈ Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim),
      ‖EF3 (2 * Real.pi * u, s₂, c') - EF3 (2 * Real.pi * u, s₁, c)‖ ≤
        R.C_err_ode * (etaN N) ^ 7 * max |s₂ - s₁| |c' - c| := by
    intro u s₁ hs₁ s₂ hs₂
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun q : ℝ × ℝ => EF3 (2 * Real.pi * u, q.1, q.2))
      (s := Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
      (C := R.C_err_ode * (etaN N) ^ 7)
      (fun q hq => ((hEF3_cd.contDiffAt ((isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds
        ⟨trivial, hbox_U'2 q.1 hq.1 q.2 hq.2⟩)).comp q (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      (fun q hq => by
        let emb : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
          LinearMap.mkContinuous
            { toFun := fun v => (0, v.1, v.2)
              map_add' := fun a b => by ext <;> simp
              map_smul' := fun r a => by ext <;> simp }
            1 fun v => by
              dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
              rw [one_mul, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        have hemb1 : ‖emb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        have hfun : (fun z : ℝ × ℝ => EF3 (2 * Real.pi * u, z.1, z.2)) =
            (fun w : ℝ × ℝ × ℝ => EF3 (w + (2 * Real.pi * u, 0, 0))) ∘ emb := by
          funext z; dsimp only [Function.comp_def, emb, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]; congr 1; ext <;> simp
        rw [hfun, ← norm_iteratedFDeriv_one]
        have hsh_open : IsOpen {w : ℝ × ℝ × ℝ | w + (2 * Real.pi * u, 0, 0) ∈ Set.univ ×ˢ (U_s' ×ˢ U_c')} :=
          (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage (continuous_id.add continuous_const)
        have hsh_cd : ContDiffOn ℝ ∞ (fun w => EF3 (w + (2 * Real.pi * u, 0, 0)))
            {w | w + (2 * Real.pi * u, 0, 0) ∈ Set.univ ×ˢ (U_s' ×ˢ U_c')} :=
          hEF3_cd.comp (contDiff_id.add contDiff_const).contDiffOn fun _ hw => hw
        have hmem : emb q + (2 * Real.pi * u, 0, 0) ∈ Set.univ ×ˢ (U_s' ×ˢ U_c') := by
          refine ⟨trivial, ?_⟩
          simpa [emb] using hbox_U'2 q.1 hq.1 q.2 hq.2
        have h1 := norm_iteratedFDeriv_comp_clm_le emb hemb1 hsh_open hsh_cd hmem 1
        rw [iteratedFDeriv_comp_add_right] at h1
        exact h1.trans (hef_bd 1 (by omega) _ hmem))
      hconv2 (x := (s₁, c)) (y := (s₂, c')) ⟨hs₁, hc⟩ ⟨hs₂, hc'⟩
    simpa [Prod.norm_def, Real.norm_eq_abs] using hmvt
  -- Compute `ΔS` and `ΔX` along `M₁.fixedGraph` for `dist_fixedGraph_le`!
  have hS_diff : ∀ u, |M₂.S u (M₁.fixedGraph.1 u) - M₁.S u (M₁.fixedGraph.1 u)| ≤
      (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1)) * (muN N) ^ 3 * |c' - c| := by
    intro u
    set w := M₁.fixedGraph.1 u
    have hw : w ∈ Icc (-d₀) d₀ := M₁.fixedGraph.2.2.1 u
    have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hF0' : F_aut (R.s_star N c') c' = 0 := (hss_prop c' hc').2
    have hF0 : F_aut (R.s_star N c) c = 0 := (hss_prop c hc).2
    have hdiff_eq : M₂.S u w - M₁.S u w =
        muN N * ((F_aut (R.s_star N c' + w) c' - F_aut (R.s_star N c') c') -
          (F_aut (R.s_star N c + w) c - F_aut (R.s_star N c) c)) +
        ((EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).2 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).2) := by
      rw [hMS₂ u w hw_o, hMS₁ u w hw_o, hF0', hF0]
      dsimp only [EF3]; ring
    rw [hdiff_eq]
    have h1 := hdiff_2d F_aut R.C_F_bd (by linarith [R.hCF_bd]) hF_cd
      (fun q hq => (hFΩ_bd 2 (by omega) q hq).2.2) w hw
    have h2 := hEF3_mvt u (R.s_star N c + w) (hsc_in c hc w hw).1 (R.s_star N c' + w) (hsc_in c' hc' w hw).1
    have h2' : |(EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).2 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).2| ≤
        R.C_err_ode * (u_s + 1) * (muN N) ^ 3 * |c' - c| := by
      have hsnd : |(EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).2 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).2| ≤
          ‖EF3 (2 * Real.pi * u, R.s_star N c' + w, c') - EF3 (2 * Real.pi * u, R.s_star N c + w, c)‖ := by
        rw [Prod.norm_def, Prod.snd_sub, Real.norm_eq_abs]; exact le_max_right _ _
      have hmax : max |(R.s_star N c' + w) - (R.s_star N c + w)| |c' - c| ≤ (u_s + 1) * |c' - c| := by
        have : (R.s_star N c' + w) - (R.s_star N c + w) = R.s_star N c' - R.s_star N c := by ring
        rw [this]
        exact max_le (hss_dist.trans (by nlinarith [abs_nonneg (c' - c)]))
          (by nlinarith [hu_s_pos, abs_nonneg (c' - c)])
      calc _ ≤ R.C_err_ode * (etaN N) ^ 7 * ((u_s + 1) * |c' - c|) :=
            (hsnd.trans h2).trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        _ ≤ R.C_err_ode * (muN N) ^ 3 * ((u_s + 1) * |c' - c|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη7_μ3 R.hCerr_ode.le) (by positivity)
        _ = R.C_err_ode * (u_s + 1) * (muN N) ^ 3 * |c' - c| := by ring
    have htri := abs_add_le
      (muN N * ((F_aut (R.s_star N c' + w) c' - F_aut (R.s_star N c') c') -
        (F_aut (R.s_star N c + w) c - F_aut (R.s_star N c) c)))
      ((EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).2 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).2)
    rw [abs_mul, abs_of_pos hμ_pos] at htri
    have hw1 := hw1_bd u
    have h1' : muN N * |(F_aut (R.s_star N c' + w) c' - F_aut (R.s_star N c') c') -
        (F_aut (R.s_star N c + w) c - F_aut (R.s_star N c) c)| ≤
        R.C_F_bd * (u_s + 1) * C_48 * (muN N) ^ 3 * |c' - c| := by
      calc _ ≤ muN N * (R.C_F_bd * (u_s + 1) * |c' - c| * (C_48 * (muN N) ^ 2)) :=
            mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hw1 (by positivity))) hμ_pos.le
        _ = R.C_F_bd * (u_s + 1) * C_48 * (muN N) ^ 3 * |c' - c| := by ring
    linarith
  have hX_diff : ∀ u, |M₂.X u (M₁.fixedGraph.1 u) - M₁.X u (M₁.fixedGraph.1 u)| ≤
      (2 + R.C_Ω + R.C_err_ode) * (u_s + 1) * |c' - c| := by
    intro u
    set w := M₁.fixedGraph.1 u
    have hw : w ∈ Icc (-d₀) d₀ := M₁.fixedGraph.2.2.1 u
    have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hdiff_eq : M₂.X u w - M₁.X u w =
        (Ω_aut (R.s_star N c' + w) c' - Ω_aut (R.s_star N c + w) c) / (2 * Real.pi) +
        ((EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).1 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).1) / (2 * Real.pi) := by
      rw [hMX₂ u w hw_o, hMX₁ u w hw_o]; dsimp only [EF3, Ω_aut]; field_simp [h2pi_pos.ne']; ring
    rw [hdiff_eq]
    -- Bound `|(Ω_aut (s₂, c') - Ω_aut (s₁, c)) / (2π)|`:
    let ΔΩ : ℝ × ℝ → ℝ := fun q => Ω_aut q.1 q.2 - 2 * Real.pi * (2 * (N : ℝ) + q.1)
    have hΔΩ_cd : ContDiffOn ℝ ∞ ΔΩ (U_s' ×ˢ U_c') :=
      hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
    have hmvt_Δ := Convex.norm_image_sub_le_of_norm_fderiv_le (f := ΔΩ)
      (s := Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
      (C := R.C_Ω * 2)
      (fun q hq => (hΔΩ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hbox_U'2 q.1 hq.1 q.2 hq.2))).differentiableAt (by simp))
      (fun q hq => by
        have h1 := (hFΩ_bd 1 (by omega) q (hbox_U'2 q.1 hq.1 q.2 hq.2)).2.1
        rw [norm_iteratedFDeriv_one] at h1
        have hμ_η : muN N + (etaN N) ^ 2 ≤ 2 := by nlinarith [hμ1, etaN_le_one hN1, etaN_pos hN1]
        exact h1.trans (mul_le_mul_of_nonneg_left hμ_η R.hCΩ.le))
      hconv2 (x := (R.s_star N c + w, c)) (y := (R.s_star N c' + w, c'))
      (hsc_in c hc w hw) (hsc_in c' hc' w hw)
    have hnd : ‖(R.s_star N c' + w, c') - (R.s_star N c + w, c)‖ ≤ (u_s + 1) * |c' - c| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      have : R.s_star N c' + w - (R.s_star N c + w) = R.s_star N c' - R.s_star N c := by ring
      rw [this]
      exact max_le (hss_dist.trans (by nlinarith [abs_nonneg (c' - c)]))
        (by nlinarith [hu_s_pos, abs_nonneg (c' - c)])
    have hΩ_step : |(Ω_aut (R.s_star N c' + w) c' - Ω_aut (R.s_star N c + w) c) / (2 * Real.pi)| ≤
        (2 + R.C_Ω) * (u_s + 1) * |c' - c| := by
      have hsp : (Ω_aut (R.s_star N c' + w) c' - Ω_aut (R.s_star N c + w) c) / (2 * Real.pi) =
          (R.s_star N c' - R.s_star N c) + (ΔΩ (R.s_star N c' + w, c') - ΔΩ (R.s_star N c + w, c)) / (2 * Real.pi) := by
        dsimp only [ΔΩ]; field_simp [h2pi_pos.ne']; ring
      rw [hsp]
      have htri := abs_add_le (R.s_star N c' - R.s_star N c)
        ((ΔΩ (R.s_star N c' + w, c') - ΔΩ (R.s_star N c + w, c)) / (2 * Real.pi))
      rw [abs_div, abs_of_pos h2pi_pos] at htri
      rw [Real.norm_eq_abs] at hmvt_Δ
      have h2pi_inv2 : (2 : ℝ) / (2 * Real.pi) ≤ 1 := by rw [div_le_one h2pi_pos]; linarith [Real.pi_gt_three]
      have hΔ1 : |ΔΩ (R.s_star N c' + w, c') - ΔΩ (R.s_star N c + w, c)| / (2 * Real.pi) ≤
          R.C_Ω * ((u_s + 1) * |c' - c|) := by
        have h1 := hmvt_Δ.trans (mul_le_mul_of_nonneg_left hnd (by positivity))
        calc _ ≤ (R.C_Ω * 2 * ((u_s + 1) * |c' - c|)) / (2 * Real.pi) := div_le_div_of_nonneg_right h1 h2pi_pos.le
          _ = (2 / (2 * Real.pi)) * (R.C_Ω * ((u_s + 1) * |c' - c|)) := by ring
          _ ≤ 1 * (R.C_Ω * ((u_s + 1) * |c' - c|)) := mul_le_mul_of_nonneg_right h2pi_inv2 (by positivity)
          _ = _ := one_mul _
      nlinarith [htri, hss_dist, hΔ1, abs_nonneg (c' - c)]
    have hEF1 : |((EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).1 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).1) / (2 * Real.pi)| ≤
        R.C_err_ode * (u_s + 1) * |c' - c| := by
      rw [abs_div, abs_of_pos h2pi_pos]
      have h2 := hEF3_mvt u (R.s_star N c + w) (hsc_in c hc w hw).1 (R.s_star N c' + w) (hsc_in c' hc' w hw).1
      have hfst : |(EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).1 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).1| ≤
          ‖EF3 (2 * Real.pi * u, R.s_star N c' + w, c') - EF3 (2 * Real.pi * u, R.s_star N c + w, c)‖ := by
        rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs]; exact le_max_left _ _
      have hmax : max |(R.s_star N c' + w) - (R.s_star N c + w)| |c' - c| ≤ (u_s + 1) * |c' - c| := by
        have : (R.s_star N c' + w) - (R.s_star N c + w) = R.s_star N c' - R.s_star N c := by ring
        rw [this]
        exact max_le (hss_dist.trans (by nlinarith [abs_nonneg (c' - c)]))
          (by nlinarith [hu_s_pos, abs_nonneg (c' - c)])
      have hη7_1 : (etaN N) ^ 7 ≤ 1 := pow_le_one₀ (etaN_pos hN1).le (etaN_le_one hN1)
      calc _ ≤ |(EF3 (2 * Real.pi * u, R.s_star N c' + w, c')).1 - (EF3 (2 * Real.pi * u, R.s_star N c + w, c)).1| :=
            div_le_self (abs_nonneg _) h2pi_ge1
        _ ≤ R.C_err_ode * (etaN N) ^ 7 * ((u_s + 1) * |c' - c|) :=
            (hfst.trans h2).trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        _ ≤ R.C_err_ode * 1 * ((u_s + 1) * |c' - c|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη7_1 R.hCerr_ode.le) (by positivity)
        _ = R.C_err_ode * (u_s + 1) * |c' - c| := by ring
    exact (abs_add_le _ _).trans (by linarith)
  -- Apply `StripMap.dist_fixedGraph_le`!
  have hdist_h : dist M₂.fixedGraph.1 M₁.fixedGraph.1 ≤ C_param * muN N * |c' - c| := by
    have h1 := StripMap.dist_fixedGraph_le M₂ M₁ (by rw [hML₂, hML₁])
      (by positivity) (by positivity) hS_diff hX_diff
    have hinv_q : (1 - (M₂.contrRate : ℝ))⁻¹ ≤ (4 / R.b_lo) * (muN N)⁻¹ := by
      have hpos1 : 0 < (R.b_lo / 4) * muN N := by positivity
      have hpos2 : 0 < 1 - (M₂.contrRate : ℝ) := by linarith [hq₂]
      have hle : (R.b_lo / 4) * muN N ≤ 1 - (M₂.contrRate : ℝ) := by linarith [hq₂]
      calc (1 - (M₂.contrRate : ℝ))⁻¹ ≤ ((R.b_lo / 4) * muN N)⁻¹ := inv_anti₀ hpos1 hle
        _ = (4 / R.b_lo) * (muN N)⁻¹ := by field_simp [R.hblo_pos.ne', hμ_pos.ne']
    have hsum_bd : (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1)) * (muN N) ^ 3 * |c' - c| +
        M₂.L * ((2 + R.C_Ω + R.C_err_ode) * (u_s + 1) * |c' - c|) ≤
        (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) + (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) *
          (muN N) ^ 2 * |c' - c| := by
      rw [hML₂]
      have hμ32 : (muN N) ^ 3 ≤ (muN N) ^ 2 := by nlinarith [hμ_pos, hμ1, sq_nonneg (muN N)]
      have hnn : 0 ≤ (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1)) * |c' - c| := by positivity
      nlinarith [hμ32, hnn]
    have hM2_nn : 0 ≤ M₂.L := by rw [hML₂]; exact sq_nonneg _
    have hu1_nn : 0 ≤ u_s + 1 := by linarith only [hu_s_pos]
    have h2C_nn : 0 ≤ 2 + R.C_Ω + R.C_err_ode := by linarith only [hCΩ0, hCerr0]
    have hsum_nn : 0 ≤ (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1)) * (muN N) ^ 3 * |c' - c| +
        M₂.L * ((2 + R.C_Ω + R.C_err_ode) * (u_s + 1) * |c' - c|) :=
      add_nonneg
        (mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hCF0.le hu1_nn) hC48_pos.le)
          (mul_nonneg hCerr0.le hu1_nn)) (pow_nonneg hμ_pos.le 3)) (abs_nonneg _))
        (mul_nonneg hM2_nn (mul_nonneg (mul_nonneg h2C_nn hu1_nn) (abs_nonneg _)))
    have hinv_nn : 0 ≤ (4 / R.b_lo) * (muN N)⁻¹ :=
      mul_nonneg (div_nonneg (by norm_num) hblo0.le) (inv_nonneg.mpr hμ_pos.le)
    calc dist M₂.fixedGraph.1 M₁.fixedGraph.1
        ≤ ((4 / R.b_lo) * (muN N)⁻¹) *
          ((R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) + (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) *
            (muN N) ^ 2 * |c' - c|) :=
          h1.trans (mul_le_mul hinv_q hsum_bd hsum_nn hinv_nn)
      _ = ((4 / R.b_lo) * (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) +
          (2 + R.C_Ω + R.C_err_ode) * (u_s + 1))) * muN N * |c' - c| := by
          field_simp [hμ_pos.ne']
      _ ≤ C_param * muN N * |c' - c| := by
          have : (4 / R.b_lo) * (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) +
              (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) ≤ C_param := by dsimp only [C_param]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hμ_pos.le) (abs_nonneg _)
  have hh_y : |M₂.fixedGraph.1 y - M₁.fixedGraph.1 y| ≤ C_param * muN N * |c' - c| := by
    have := BoundedContinuousFunction.dist_coe_le_dist (f := M₂.fixedGraph.1) (g := M₁.fixedGraph.1) y
    rw [Real.dist_eq] at this
    exact this.trans hdist_h
  -- Finally split `T₂ y - T₁ y = (β c' - β c) + (U₂(h₂) - U₂(h₁)) + ((U₂(h₁)-U₂(0)) - (U₁(h₁)-U₁(0))) + (e₂ - e₁)`!
  set w₁ := M₁.fixedGraph.1 y
  set w₂ := M₂.fixedGraph.1 y
  have hw₁ : w₁ ∈ Icc (-d₀) d₀ := M₁.fixedGraph.2.2.1 y
  have hw₂ : w₂ ∈ Icc (-d₀) d₀ := M₂.fixedGraph.2.2.1 y
  have hw₁_o : w₁ ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩
  have hw₂_o : w₂ ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩
  have hsplit : (stripBaseLift M₂).toFun y - (stripBaseLift M₁).toFun y =
      (β N c' - β N c) +
      (Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi) +
      ((Ω_aut (R.s_star N c' + w₁) c' - Ω_aut (R.s_star N c') c') -
       (Ω_aut (R.s_star N c + w₁) c - Ω_aut (R.s_star N c) c)) / (2 * Real.pi) +
      ((EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c')).1 -
       (EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)).1) / (2 * Real.pi) := by
    change M₂.X y w₂ - M₁.X y w₁ = _
    rw [hMX₂ y w₂ hw₂_o, hMX₁ y w₁ hw₁_o]
    dsimp only [β, EF3, Ω_aut]; field_simp [h2pi_pos.ne']; ring
  rw [hsplit]
  -- Bound term 2: `|Ω_aut (s'+w₂) c' - Ω_aut (s'+w₁) c'| / (2π) ≤ (2 + C_Ω) * |w₂ - w₁|`!
  have ht2 : |(Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi)| ≤
      (2 + R.C_Ω) * C_param * muN N * |c' - c| := by
    let ΔΩ : ℝ → ℝ := fun s => Ω_aut s c' - 2 * Real.pi * (2 * (N : ℝ) + s)
    have hsp : (Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi) =
        (w₂ - w₁) + (ΔΩ (R.s_star N c' + w₂) - ΔΩ (R.s_star N c' + w₁)) / (2 * Real.pi) := by
      dsimp only [ΔΩ]; field_simp [h2pi_pos.ne']; ring
    rw [hsp]
    have hΔ_cd : ContDiffOn ℝ ∞ (Function.uncurry (fun s c'' => Ω_aut s c'' - 2 * Real.pi * (2 * (N : ℝ) + s))) (U_s' ×ˢ U_c') :=
      hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := ΔΩ) (s := Icc (I.s₀ - R.δ_s_lim) (I.s₀ + R.δ_s_lim)) (C := R.C_Ω * 2)
      (fun s hs => ((hΔ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (hbox_U'2 s hs c' hc'))).comp s (contDiffAt_id.prodMk (contDiffAt_const (c := c')))).differentiableAt (by simp))
      (fun s hs => by
        rw [Real.norm_eq_abs]
        have h1 := abs_iteratedDeriv_slice1_le
          (f := fun s c'' => Ω_aut s c'' - 2 * Real.pi * (2 * (N : ℝ) + s))
          isOpen_Ioo isOpen_Ioo hΔ_cd
          (hbox_U'2 s hs c' hc').1 (hbox_U'2 s hs c' hc').2 1
        rw [iteratedDeriv_one] at h1
        have h2 := (hFΩ_bd 1 (by omega) (s, c') (hbox_U'2 s hs c' hc')).2.1
        have hμ_η : muN N + (etaN N) ^ 2 ≤ 2 := by nlinarith [hμ1, etaN_le_one hN1, etaN_pos hN1]
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hμ_η R.hCΩ.le)))
      (convex_Icc _ _) (x := R.s_star N c' + w₁) (y := R.s_star N c' + w₂)
      (hsc_in c' hc' w₁ hw₁).1 (hsc_in c' hc' w₂ hw₂).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hsub_w : (R.s_star N c' + w₂) - (R.s_star N c' + w₁) = w₂ - w₁ := by ring
    rw [hsub_w] at hmvt
    have h2pi_inv2 : (2 : ℝ) / (2 * Real.pi) ≤ 1 := by rw [div_le_one h2pi_pos]; linarith [Real.pi_gt_three]
    have htri := abs_add_le (w₂ - w₁) ((ΔΩ (R.s_star N c' + w₂) - ΔΩ (R.s_star N c' + w₁)) / (2 * Real.pi))
    rw [abs_div, abs_of_pos h2pi_pos] at htri
    have hΔb : |ΔΩ (R.s_star N c' + w₂) - ΔΩ (R.s_star N c' + w₁)| / (2 * Real.pi) ≤ R.C_Ω * |w₂ - w₁| := by
      calc _ ≤ (R.C_Ω * 2 * |w₂ - w₁|) / (2 * Real.pi) := div_le_div_of_nonneg_right hmvt h2pi_pos.le
        _ = (2 / (2 * Real.pi)) * (R.C_Ω * |w₂ - w₁|) := by ring
        _ ≤ 1 * (R.C_Ω * |w₂ - w₁|) := mul_le_mul_of_nonneg_right h2pi_inv2 (by positivity)
        _ = _ := one_mul _
    have h1 : |(w₂ - w₁) + (ΔΩ (R.s_star N c' + w₂) - ΔΩ (R.s_star N c' + w₁)) / (2 * Real.pi)| ≤
        (2 + R.C_Ω) * |w₂ - w₁| := by nlinarith [htri, hΔb, abs_nonneg (w₂ - w₁)]
    exact h1.trans (by
      calc (2 + R.C_Ω) * |w₂ - w₁| ≤ (2 + R.C_Ω) * (C_param * muN N * |c' - c|) :=
            mul_le_mul_of_nonneg_left hh_y (by positivity)
        _ = (2 + R.C_Ω) * C_param * muN N * |c' - c| := by ring)
  -- Bound term 3: `|((Ω_aut(s'+w₁,c') - Ω_aut(s',c')) - (Ω_aut(s+w₁,c) - Ω_aut(s,c))) / (2π)|`!
  have ht3 : |((Ω_aut (R.s_star N c' + w₁) c' - Ω_aut (R.s_star N c') c') -
       (Ω_aut (R.s_star N c + w₁) c - Ω_aut (R.s_star N c) c)) / (2 * Real.pi)| ≤
      (2 + R.C_Ω) * (u_s + 1) * C_48 * muN N * |c' - c| := by
    let ΔΩ : ℝ → ℝ → ℝ := fun s c'' => Ω_aut s c'' - 2 * Real.pi * (2 * (N : ℝ) + s)
    have hsp : (Ω_aut (R.s_star N c' + w₁) c' - Ω_aut (R.s_star N c') c') -
        (Ω_aut (R.s_star N c + w₁) c - Ω_aut (R.s_star N c) c) =
        (ΔΩ (R.s_star N c' + w₁) c' - ΔΩ (R.s_star N c') c') -
        (ΔΩ (R.s_star N c + w₁) c - ΔΩ (R.s_star N c) c) := by dsimp only [ΔΩ]; ring
    rw [hsp, abs_div, abs_of_pos h2pi_pos]
    have hΔ_cd : ContDiffOn ℝ ∞ (Function.uncurry ΔΩ) (U_s' ×ˢ U_c') :=
      hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
    have h1 := hdiff_2d ΔΩ (R.C_Ω * 2) (by positivity) hΔ_cd
      (fun q hq => by
        have h2 := (hFΩ_bd 2 (by omega) q hq).2.1
        have hμ_η : muN N + (etaN N) ^ 2 ≤ 2 := by nlinarith [hμ1, etaN_le_one hN1, etaN_pos hN1]
        exact h2.trans (mul_le_mul_of_nonneg_left hμ_η R.hCΩ.le)) w₁ hw₁
    have h2pi_inv2 : (2 : ℝ) / (2 * Real.pi) ≤ 1 := by rw [div_le_one h2pi_pos]; linarith [Real.pi_gt_three]
    have hw1' : |w₁| ≤ C_48 * muN N := by
      have hμ2 : (muN N) ^ 2 ≤ muN N := by nlinarith only [hμ_pos, hμ1]
      exact (hw1_bd y).trans (mul_le_mul_of_nonneg_left hμ2 hC48_pos.le)
    calc _ ≤ (R.C_Ω * 2 * (u_s + 1) * |c' - c| * (C_48 * muN N)) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left hw1' (by positivity))) h2pi_pos.le
      _ = (2 / (2 * Real.pi)) * (R.C_Ω * (u_s + 1) * C_48 * muN N * |c' - c|) := by ring
      _ ≤ 1 * (R.C_Ω * (u_s + 1) * C_48 * muN N * |c' - c|) :=
          mul_le_mul_of_nonneg_right h2pi_inv2 (by positivity)
      _ ≤ (2 + R.C_Ω) * (u_s + 1) * C_48 * muN N * |c' - c| := by
          have hnn : 0 ≤ (u_s + 1) * C_48 * muN N * |c' - c| := by positivity
          nlinarith only [hnn]
  -- Bound term 4: `|(EF3(..., s'+w₂, c').1 - EF3(..., s+w₁, c).1) / (2π)|`!
  have ht4 : |((EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c')).1 -
       (EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)).1) / (2 * Real.pi)| ≤
      R.C_err_ode * (u_s + C_param + 1) * muN N * |c' - c| := by
    rw [abs_div, abs_of_pos h2pi_pos]
    have h2 := hEF3_mvt y (R.s_star N c + w₁) (hsc_in c hc w₁ hw₁).1
      (R.s_star N c' + w₂) (hsc_in c' hc' w₂ hw₂).1
    have hfst : |(EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c')).1 -
        (EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)).1| ≤
        ‖EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c') - EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)‖ := by
      rw [Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs]; exact le_max_left _ _
    have hmax : max |(R.s_star N c' + w₂) - (R.s_star N c + w₁)| |c' - c| ≤
        (u_s + C_param + 1) * |c' - c| := by
      have hsp : (R.s_star N c' + w₂) - (R.s_star N c + w₁) = (R.s_star N c' - R.s_star N c) + (w₂ - w₁) := by ring
      rw [hsp]
      have htri := abs_add_le (R.s_star N c' - R.s_star N c) (w₂ - w₁)
      have h1 : |w₂ - w₁| ≤ C_param * |c' - c| :=
        hh_y.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCparam_pos.le hμ1) (abs_nonneg _))
      have hle1 : |(R.s_star N c' - R.s_star N c) + (w₂ - w₁)| ≤ (u_s + C_param + 1) * |c' - c| := by
        have hsum : u_s * |c' - c| + C_param * |c' - c| ≤ (u_s + C_param + 1) * |c' - c| := by
          have := abs_nonneg (c' - c); linarith only [this]
        linarith only [htri, hss_dist, h1, hsum]
      have hle2 : |c' - c| ≤ (u_s + C_param + 1) * |c' - c| := by
        have hge1 : (1 : ℝ) ≤ u_s + C_param + 1 := by linarith only [hu_s_pos, hCparam_pos]
        simpa [one_mul] using mul_le_mul_of_nonneg_right hge1 (abs_nonneg (c' - c))
      exact max_le hle1 hle2
    have hη7_μ : (etaN N) ^ 7 ≤ muN N := hη7_μ3.trans (by
      have hμ2 : (muN N) ^ 2 ≤ 1 := by nlinarith only [hμ_pos, hμ1]
      have h1 : (muN N) ^ 3 = muN N * (muN N) ^ 2 := by ring
      rw [h1]; exact mul_le_of_le_one_right hμ_pos.le hμ2)
    calc _ ≤ |(EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c')).1 - (EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)).1| :=
          div_le_self (abs_nonneg _) h2pi_ge1
      _ ≤ R.C_err_ode * (etaN N) ^ 7 * ((u_s + C_param + 1) * |c' - c|) :=
          (hfst.trans h2).trans (mul_le_mul_of_nonneg_left hmax (by positivity))
      _ ≤ R.C_err_ode * muN N * ((u_s + C_param + 1) * |c' - c|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη7_μ R.hCerr_ode.le) (by positivity)
      _ = R.C_err_ode * (u_s + C_param + 1) * muN N * |c' - c| := by ring
  have htri1 := abs_add_le
    (((β N c' - β N c) + (Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi)) +
     ((Ω_aut (R.s_star N c' + w₁) c' - Ω_aut (R.s_star N c') c') -
      (Ω_aut (R.s_star N c + w₁) c - Ω_aut (R.s_star N c) c)) / (2 * Real.pi))
    (((EF3 (2 * Real.pi * y, R.s_star N c' + w₂, c')).1 -
      (EF3 (2 * Real.pi * y, R.s_star N c + w₁, c)).1) / (2 * Real.pi))
  have htri2 := abs_add_le
    ((β N c' - β N c) + (Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi))
    (((Ω_aut (R.s_star N c' + w₁) c' - Ω_aut (R.s_star N c') c') -
      (Ω_aut (R.s_star N c + w₁) c - Ω_aut (R.s_star N c) c)) / (2 * Real.pi))
  have htri3 := abs_add_le (β N c' - β N c)
    ((Ω_aut (R.s_star N c' + w₂) c' - Ω_aut (R.s_star N c' + w₁) c') / (2 * Real.pi))
  have hCT_def : C_T_lip = (2 + R.C_Ω) * C_param + (2 + R.C_Ω) * (u_s + 1) * C_48 +
      R.C_err_ode * (u_s + C_param + 1) + 1 := rfl
  nlinarith only [htri1, htri2, htri3, ht2, ht3, ht4, hCT_def, hμ_pos, abs_nonneg (c' - c)]


set_option maxHeartbeats 800000 in
private lemma band_dioph_data (I : BandInput) (R : BandReturnData I)
    (C_48 C_fl : ℝ) (hC48_pos : 0 < C_48) (hCfl_pos : 0 < C_fl)
    (hflow_fd : ∀ {s_outer_lo s_lo s_hi s_outer_hi ω₀ ε τ_ext : ℝ},
      s_outer_lo < s_lo → s_lo < s_hi → s_hi < s_outer_hi →
      0 ≤ ε → ε ≤ 1 → 0 < τ_ext →
      ∀ {P_x P_s : ℝ → ℝ → ℝ → ℝ},
        (∀ θ ∈ Icc (-3 * Real.pi) (3 * Real.pi),
          ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (P_x θ q.1 q.2, P_s θ q.1 q.2))
            (Set.univ ×ˢ Ioo s_outer_lo s_outer_hi)) →
        (∀ θ ∈ Icc (-3 * Real.pi) (3 * Real.pi),
          ∀ q ∈ (Set.univ : Set ℝ) ×ˢ Ioo s_outer_lo s_outer_hi,
            ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => (P_x θ z.1 z.2, P_s θ z.1 z.2)) q‖ ≤ ε) →
        ∀ {x_sol s_sol : ℝ → ℝ → ℝ → ℝ},
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (x_sol p.1 p.2.1 p.2.2, s_sol p.1 p.2.1 p.2.2))
            (Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ×ˢ Set.univ ×ˢ Ioo s_lo s_hi) →
          (∀ x s, s ∈ Ioo s_lo s_hi → x_sol 0 x s = x ∧ s_sol 0 x s = s) →
          (∀ θ x s, |θ| ≤ 3 * Real.pi → s ∈ Ioo s_lo s_hi →
            s_sol θ x s ∈ Ioo s_outer_lo s_outer_hi ∧
            HasDerivAt (fun τ => x_sol τ x s) (ω₀ + s_sol θ x s + P_x θ (x_sol θ x s) (s_sol θ x s)) θ ∧
            HasDerivAt (fun τ => s_sol τ x s) (P_s θ (x_sol θ x s) (s_sol θ x s)) θ) →
          ∀ θ x s, |θ| ≤ 3 * Real.pi → s ∈ Ioo s_lo s_hi →
            ‖fderiv ℝ (fun q : ℝ × ℝ =>
              (x_sol θ q.1 q.2 - (q.1 + (ω₀ + q.2) * θ), s_sol θ q.1 q.2 - q.2)) (x, s)‖ ≤ C_fl * ε)
    (N : ℕ) (hN_ret : R.N_ret ≤ N)
    (c : ℝ) (hc : c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
    (M : StripMap (-(R.δ_s_lim / 2)) (R.δ_s_lim / 2))
    (hMX : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M.X u w = R.X_ret N (2 * Real.pi * u) (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ))
    (hMS : ∀ u, ∀ w ∈ Ioo (-2 * (R.δ_s_lim / 2)) (2 * (R.δ_s_lim / 2)),
      M.S u w = R.S_ret N (2 * Real.pi * u) (R.s_star N c + w) c - R.s_star N c)
    (hM_c48 : ∀ k ≤ 48, ∀ u : ℝ, |iteratedDeriv k M.fixedGraph.1 u| ≤ C_48 * (muN N) ^ 2)
    (hfix_smooth : ContDiff ℝ ∞ M.fixedGraph.1)
    (H : ℝ → ℝ) (hH_cd : ContDiff ℝ ∞ H) (hH_per : ∀ u, H (u + 1) = H u + 1)
    (hH_conj : ∀ u, M.X (H u) (M.fixedGraph.1 (H u)) = H (u + (stripBaseLift M).transNum))
    (hH_pos : ∀ u, 0 < deriv H u)
    (α_val : ℝ) (hα_eq : α_val = (stripBaseLift M).transNum + 2 * (N : ℝ))
    (h11 : R.C_Δ * etaN N ≤ min (1 / 8) ((R.δ_s_lim / 2) / 16))
    (h12 : 3 * Real.pi * (R.C_B * muN N + R.C_R * (etaN N) ^ 7) < min (I.δ / 8) ((R.δ_s_lim / 2) / 8))
    (h13 : C_48 * (muN N) ^ 2 < (R.δ_s_lim / 2) / 8)
    (h14 : (R.C_B + R.C_R + 1) * (etaN N) ^ 2 ≤ 1)
    (h15 : C_fl * ((R.C_B + R.C_R + 1) * (etaN N) ^ 2) ≤ 1 / 4)
    (h16 : (3 * Real.pi + 1) * (C_48 * (muN N) ^ 2) ≤ 1 / 4) :
    ∃ (s₁ s₂ δ_s q : ℝ)
      (x_sol s_sol : ℝ → ℝ → ℝ → ℝ)
      (h H' : ℝ → ℝ),
      let s_lo := I.s₀ - I.δ / 2
      let s_hi := I.s₀ + I.δ / 2
      s_lo + δ_s < s₁ ∧ s₁ < s₂ ∧ s₂ < s_hi - δ_s ∧ 0 ≤ δ_s ∧ 0 < q ∧ q < 1 ∧
      (∀ θ x₁ s₁' x₂ s₂', s₁' ∈ Icc s₁ s₂ → s₂' ∈ Icc s₁ s₂ →
        |I.Δφ N θ x₁ s₁' c - I.Δφ N θ x₂ s₂' c| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|) ∧
        |I.Δs N θ x₁ s₁' c - I.Δs N θ x₂ s₂' c| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|)) ∧
      (∀ θ x s, s ∈ Ioo s_lo s_hi → |I.Δs N θ x s c| ≤ δ_s) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => x_sol p.1 p.2.1 p.2.2)
        {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_sol p.1 p.2.1 p.2.2)
        {p | p.1 ∈ Ioo (-(3 * Real.pi)) (3 * Real.pi) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
      (∀ x₀ s₀', s₀' ∈ Ioo s_lo s_hi → x_sol 0 x₀ s₀' = x₀ ∧ s_sol 0 x₀ s₀' = s₀') ∧
      (∀ θ x₀ s₀', |θ| ≤ 3 * Real.pi → s₀' ∈ Icc s₁ s₂ → s_sol θ x₀ s₀' ∈ Ioo (s_lo + δ_s) (s_hi - δ_s)) ∧
      (∀ x₀ s₀', s₀' ∈ Icc s₁ s₂ → ∀ θ, |θ| ≤ 3 * Real.pi →
        HasDerivAt (fun τ => x_sol τ x₀ s₀')
          (2 * (N : ℝ) + s_sol θ x₀ s₀' + I.Bφ N (s_sol θ x₀ s₀') c +
            I.Rφ N θ (x_sol θ x₀ s₀') (s_sol θ x₀ s₀') c) θ ∧
        HasDerivAt (fun τ => s_sol τ x₀ s₀')
          (I.Bs N (s_sol θ x₀ s₀') c + I.Rs N θ (x_sol θ x₀ s₀') (s_sol θ x₀ s₀') c) θ) ∧
      (∀ θ x₀ s₀', |θ| ≤ 3 * Real.pi → s₀' ∈ Icc s₁ s₂ →
        x_sol θ (x₀ + 2 * Real.pi) s₀' = x_sol θ x₀ s₀' + 2 * Real.pi ∧
        s_sol θ (x₀ + 2 * Real.pi) s₀' = s_sol θ x₀ s₀') ∧
      ContDiff ℝ ∞ h ∧
      (∀ u, h (u + 1) = h u) ∧
      (∀ u, h u ∈ Ioo s₁ s₂) ∧
      (∀ θ u, |θ| ≤ 3 * Real.pi → s_sol θ (2 * Real.pi * u) (h u) ∈ Ioo (s₁ + 2 * δ_s) (s₂ - 2 * δ_s)) ∧
      (∀ u, s_sol (2 * Real.pi) (2 * Real.pi * u) (h u) =
        h (x_sol (2 * Real.pi) (2 * Real.pi * u) (h u) / (2 * Real.pi))) ∧
      (∀ θ u, |θ| ≤ 3 * Real.pi →
        0 < deriv (fun w =>
          x_sol θ (2 * Real.pi * w) (h w) +
            I.Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c) u) ∧
      (∀ u s, s ∈ Icc s₁ s₂ →
        s_sol (2 * Real.pi) (2 * Real.pi * u) s ∈ Icc s₁ s₂ ∧
        |s_sol (2 * Real.pi) (2 * Real.pi * u) s -
          h (x_sol (2 * Real.pi) (2 * Real.pi * u) s / (2 * Real.pi))| ≤ q * |s - h u|) ∧
      ContDiff ℝ ∞ H' ∧
      (∀ u, H' (u + 1) = H' u + 1) ∧
      (∀ u, 0 < deriv H' u) ∧
      (∀ u, H' (u + α_val) = x_sol (2 * Real.pi) (2 * Real.pi * H' u) (h (H' u)) / (2 * Real.pi)) := by
  let d₀ : ℝ := R.δ_s_lim / 2
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [R.hδs_pos]
  set U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
  set U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
  set U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
  set U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
  have hN0 : I.N₀ ≤ N := le_trans (le_trans (le_max_left _ _) R.hN_ret) hN_ret
  have hN1 : 1 ≤ N := by have := R.hN_ret; omega
  have hμ_pos : 0 < muN N := muN_pos hN1
  have hη_pos : 0 < etaN N := etaN_pos hN1
  have hμ1 : muN N ≤ 1 := (muN_le_etaN hN1).trans (etaN_le_one hN1)
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨hBφ_cd, hBs_cd, hΔφ_cd4, hΔs_cd4, hRφ_cd4, hRs_cd4, hB_bd, hΔR_bd⟩ := R.hprod_all N hN_ret
  obtain ⟨_, _, _, _, htraj, _, _, hss_prop, _, _⟩ := R.hret_all N hN_ret
  have hsm_per := I.hsmooth_per N hN0
  -- Define `s_lo, s_hi, s₁, s₂, δ_s, h`!
  set s_lo := I.s₀ - I.δ / 2
  set s_hi := I.s₀ + I.δ / 2
  set s₁ := R.s_star N c - d₀
  set s₂ := R.s_star N c + d₀
  set δ_s := R.C_Δ * etaN N
  set h : ℝ → ℝ := fun u => R.s_star N c + M.fixedGraph.1 u
  have hc_U : c ∈ U_c := ⟨by linarith [hc.1, R.hδ₁_le, I.hδ], by linarith [hc.2, R.hδ₁_le, I.hδ]⟩
  have hc_U' : c ∈ U_c' := ⟨by linarith [hc.1, R.hδ₁_le, I.hδ], by linarith [hc.2, R.hδ₁_le, I.hδ]⟩
  have hs_lo_lt : s_lo < s₁ := by
    have hss := (hss_prop c hc).1
    dsimp only [s_lo, s₁, d₀]; linarith [hss.1, R.hδs_le, I.hδ]
  have hs₁_lt : s₁ < s₂ := by dsimp only [s₁, s₂]; linarith
  have hs₂_lt : s₂ < s_hi := by
    have hss := (hss_prop c hc).1
    dsimp only [s_hi, s₂, d₀]; linarith [hss.2, R.hδs_le, I.hδ]
  have hδs_nn : 0 ≤ δ_s := mul_nonneg R.hCΔ hη_pos.le
  have hq_pos : 0 < max (M.contrRate : ℝ) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq_lt1 : max (M.contrRate : ℝ) (1 / 2) < 1 := max_lt M.hq_lt1 (by norm_num)
  -- Build the `|θ| ≤ 3π` flow `(x_sol, s_sol)` via `BandFlow.exists_band_flow_3pi`!
  let V_x : ℝ → ℝ → ℝ → ℝ := fun θ x s => 2 * (N : ℝ) + s + I.Bφ N s c + I.Rφ N θ x s c
  let V_s : ℝ → ℝ → ℝ → ℝ := fun θ x s => I.Bs N s c + I.Rs N θ x s c
  have hVx_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_x p.1 p.2.1 p.2.2) {p | p.2.2 ∈ U_s} := by
    have hBφ3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => I.Bφ N p.2.2 c) {p | p.2.2 ∈ U_s} :=
      hBφ_cd.comp ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).contDiffOn
        fun p hp => ⟨hp, hc_U⟩
    have hRφ3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => I.Rφ N p.1 p.2.1 p.2.2 c) {p | p.2.2 ∈ U_s} :=
      hRφ_cd4.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
        fun p hp => ⟨trivial, trivial, hp, hc_U⟩
    exact ((contDiffOn_const.add (contDiff_snd.comp contDiff_snd).contDiffOn).add hBφ3).add hRφ3
  have hVs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_s p.1 p.2.1 p.2.2) {p | p.2.2 ∈ U_s} := by
    have hBs3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => I.Bs N p.2.2 c) {p | p.2.2 ∈ U_s} :=
      hBs_cd.comp ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const).contDiffOn
        fun p hp => ⟨hp, hc_U⟩
    have hRs3 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => I.Rs N p.1 p.2.1 p.2.2 c) {p | p.2.2 ∈ U_s} :=
      hRs_cd4.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
        fun p hp => ⟨trivial, trivial, hp, hc_U⟩
    exact hBs3.add hRs3
  let M_x : ℝ := 2 * (N : ℝ) + 2 + R.C_B + R.C_R
  let M_s : ℝ := R.C_B * muN N + R.C_R * (etaN N) ^ 7
  have hMx_pos : 0 < M_x := by dsimp only [M_x]; have := R.hCB; have := R.hCR; positivity
  have hMs_pos : 0 < M_s := by dsimp only [M_s]; have := R.hCB; have := R.hCR; positivity
  have hV_bd : ∀ θ ∈ Icc (-4 * Real.pi) (4 * Real.pi), ∀ x : ℝ, ∀ s ∈ U_s, |V_x θ x s| ≤ M_x ∧ |V_s θ x s| ≤ M_s := by
    intro θ _ x s hs
    have hB0 := hB_bd 0 (by omega) (s, c) ⟨hs, hc_U⟩
    have hR0 := hΔR_bd θ 0 (by omega) (x, s, c) ⟨trivial, hs, hc_U⟩
    simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Function.uncurry] at hB0 hR0
    have hs_abs : |s| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, I.hs₀_lo, I.hs₀_hi]
    have hη2_1 : (etaN N) ^ 2 ≤ 1 := by nlinarith [etaN_pos hN1, etaN_le_one hN1]
    have hη7_1 : (etaN N) ^ 7 ≤ 1 := pow_le_one₀ (etaN_pos hN1).le (etaN_le_one hN1)
    constructor
    · dsimp only [V_x, M_x]
      have htri1 := abs_add_le (2 * (N : ℝ) + s + I.Bφ N s c) (I.Rφ N θ x s c)
      have htri2 := abs_add_le (2 * (N : ℝ) + s) (I.Bφ N s c)
      have htri3 := abs_add_le (2 * (N : ℝ)) s
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))] at htri3
      nlinarith [htri1, htri2, htri3, hs_abs, hB0.1, hR0.2.2.1, hη2_1, hη7_1, R.hCB, R.hCR]
    · dsimp only [V_s, M_s]
      exact (abs_add_le _ _).trans (add_le_add hB0.2 hR0.2.2.2)
  have hgap : 3 * Real.pi * M_s < (s_lo - (I.s₀ - I.δ)) / 2 ∧ 3 * Real.pi * M_s < (I.s₀ + I.δ - s_hi) / 2 := by
    have h1 : 3 * Real.pi * M_s < I.δ / 8 := lt_of_lt_of_le h12 (min_le_left _ _)
    dsimp only [s_lo, s_hi]; constructor <;> linarith [I.hδ]
  obtain ⟨τ_ext, hτ_ext, x_sol, s_sol, hx_cd, hs_cd, hsol0, hsol_ode_all, hsol_equiv_all⟩ :=
    exists_band_flow_3pi (s_outer_lo := I.s₀ - I.δ) (s_lo := s_lo) (s_hi := s_hi) (s_outer_hi := I.s₀ + I.δ)
      (by dsimp only [s_lo]; linarith [I.hδ]) (by dsimp only [s_lo, s_hi]; linarith [I.hδ])
      (by dsimp only [s_hi]; linarith [I.hδ]) hVx_cd hVs_cd
      (fun θ x s _ => ⟨by dsimp only [V_x]; rw [(hsm_per.2.2.2.2.2.2.2.2.1 θ x s c).2],
        by dsimp only [V_s]; rw [(hsm_per.2.2.2.2.2.2.2.2.2 θ x s c).2]⟩)
      hMx_pos hMs_pos hV_bd hgap.1 hgap.2
  -- Identify `(x_sol (2π) x s, s_sol (2π) x s) = (R.X_ret N x s c, R.S_ret N x s c)` for `s ∈ Icc s₁ s₂`!
  have hsol_2pi_eq : ∀ x : ℝ, ∀ s ∈ Icc s₁ s₂,
      x_sol (2 * Real.pi) x s = R.X_ret N x s c ∧ s_sol (2 * Real.pi) x s = R.S_ret N x s c := by
    intro x s hs
    have hs_lo_hi : s ∈ Ioo s_lo s_hi := ⟨lt_of_lt_of_le hs_lo_lt hs.1, lt_of_le_of_lt hs.2 hs₂_lt⟩
    have hs_U' : s ∈ U_s' := ⟨by dsimp only [s_lo] at hs_lo_hi; linarith [hs_lo_hi.1, I.hδ],
      by dsimp only [s_hi] at hs_lo_hi; linarith [hs_lo_hi.2, I.hδ]⟩
    obtain ⟨xt, st, hxt0, hst0, hxt2, hst2, htr⟩ := htraj x s hs_U' c hc_U'
    let W2 : Set (ℝ × ℝ) := Set.univ ×ˢ U_s
    let W3 : Set (ℝ × ℝ × ℝ) := Ioo (-4 * Real.pi) (4 * Real.pi) ×ˢ W2
    have hW3_open : IsOpen W3 := isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)
    have hW3_conv : Convex ℝ W3 := (convex_Ioo _ _).prod (convex_univ.prod (convex_Ioo _ _))
    -- Bound `‖fderiv ℝ VF3 p‖` on compact box `K_traj` containing both trajectories, or directly via `ode_unique_Icc`
    -- on the shifted interval `t ∈ [0, 2π]` using `ode_unique_Icc_zero`? Wait: `VF3` depends on `θ`, so `‖fderiv VF3‖` is
    -- continuous on a compact box `K_traj` containing both trajectories!
    let K_t : Set (ℝ × ℝ × ℝ) :=
      (fun τ => (τ, x_sol τ x s, s_sol τ x s)) '' Icc 0 (2 * Real.pi) ∪
      (fun τ => (τ, xt τ, st τ)) '' Icc 0 (2 * Real.pi)
    have hγ1_cont : ContinuousOn (fun τ => (τ, x_sol τ x s, s_sol τ x s)) (Icc 0 (2 * Real.pi)) := by
      intro τ hτ
      have ⟨_, _, hdx, hds⟩ := hsol_ode_all τ x s (abs_le.mpr ⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩) hs_lo_hi
      exact (continuousAt_id.prodMk (hdx.continuousAt.prodMk hds.continuousAt)).continuousWithinAt
    have hγ2_cont : ContinuousOn (fun τ => (τ, xt τ, st τ)) (Icc 0 (2 * Real.pi)) := by
      intro τ hτ
      have ⟨_, hdx, hds⟩ := htr τ hτ
      exact (continuousAt_id.prodMk (hdx.continuousAt.prodMk hds.continuousAt)).continuousWithinAt
    let VF3 : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1, V_x p.1 p.2.1 p.2.2, V_s p.1 p.2.1 p.2.2)
    have hVF3_cd : ContDiffOn ℝ ∞ VF3 W3 :=
      contDiffOn_const.prodMk ((hVx_cd.mono (t := W3) fun _ hp => hp.2.2).prodMk (hVs_cd.mono (t := W3) fun _ hp => hp.2.2))
    have hK_comp : IsCompact K_t :=
      (isCompact_Icc.image_of_continuousOn hγ1_cont).union (isCompact_Icc.image_of_continuousOn hγ2_cont)
    have hK_sub : K_t ⊆ W3 := by
      rintro p (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩)
      · exact ⟨⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩, trivial,
          (hsol_ode_all τ x s (abs_le.mpr ⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩) hs_lo_hi).1⟩
      · exact ⟨⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩, trivial, (htr τ hτ).1⟩
    have hbox_K : ∃ (a_x b_x a_s b_s : ℝ),
        I.s₀ - I.δ < a_s ∧ b_s < I.s₀ + I.δ ∧
        ∀ τ ∈ Icc 0 (2 * Real.pi),
          x_sol τ x s ∈ Icc a_x b_x ∧ xt τ ∈ Icc a_x b_x ∧
          s_sol τ x s ∈ Icc a_s b_s ∧ st τ ∈ Icc a_s b_s := by
      have hKne : K_t.Nonempty := ⟨(0, x_sol 0 x s, s_sol 0 x s), Or.inl ⟨0, ⟨le_rfl, h2pi_pos.le⟩, rfl⟩⟩
      obtain ⟨px_lo, _, hpx_lo⟩ := hK_comp.exists_isMinOn hKne (continuous_fst.comp continuous_snd).continuousOn
      obtain ⟨px_hi, _, hpx_hi⟩ := hK_comp.exists_isMaxOn hKne (continuous_fst.comp continuous_snd).continuousOn
      obtain ⟨ps_lo, hps_lo_m, hps_lo⟩ := hK_comp.exists_isMinOn hKne (continuous_snd.comp continuous_snd).continuousOn
      obtain ⟨ps_hi, hps_hi_m, hps_hi⟩ := hK_comp.exists_isMaxOn hKne (continuous_snd.comp continuous_snd).continuousOn
      refine ⟨px_lo.2.1, px_hi.2.1, ps_lo.2.2, ps_hi.2.2, (hK_sub hps_lo_m).2.2.1, (hK_sub hps_hi_m).2.2.2,
        fun τ hτ => ?_⟩
      have h1m : (τ, x_sol τ x s, s_sol τ x s) ∈ K_t := Or.inl ⟨τ, hτ, rfl⟩
      have h2m : (τ, xt τ, st τ) ∈ K_t := Or.inr ⟨τ, hτ, rfl⟩
      exact ⟨⟨hpx_lo h1m, hpx_hi h1m⟩, ⟨hpx_lo h2m, hpx_hi h2m⟩, ⟨hps_lo h1m, hps_hi h1m⟩, ⟨hps_lo h2m, hps_hi h2m⟩⟩
    obtain ⟨a_x, b_x, a_s, b_s, has, hbs, hbox⟩ := hbox_K
    let W_box : Set (ℝ × ℝ × ℝ) := Ioo (-Real.pi) (3 * Real.pi) ×ˢ (Ioo (a_x - 1) (b_x + 1) ×ˢ Ioo ((I.s₀ - I.δ + a_s) / 2) ((b_s + (I.s₀ + I.δ)) / 2))
    let K_box : Set (ℝ × ℝ × ℝ) := Icc (-Real.pi) (3 * Real.pi) ×ˢ (Icc (a_x - 1) (b_x + 1) ×ˢ Icc ((I.s₀ - I.δ + a_s) / 2) ((b_s + (I.s₀ + I.δ)) / 2))
    have hK_box_sub : K_box ⊆ W3 := fun p hp =>
      ⟨⟨by linarith [hp.1.1, Real.pi_pos], by linarith [hp.1.2, Real.pi_pos]⟩, trivial,
       ⟨by linarith [hp.2.2.1, has], by linarith [hp.2.2.2, hbs]⟩⟩
    obtain ⟨L_box, hL_box⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      ((hVF3_cd.fderiv_of_isOpen hW3_open (m := 1) (by simp)).continuousOn.mono hK_box_sub)
    have hW_box_sub_K : W_box ⊆ K_box := fun p hp =>
      ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.1.le, hp.2.1.2.le⟩, ⟨hp.2.2.1.le, hp.2.2.2.le⟩⟩
    have huniq := ode_unique_Icc_zero (E := ℝ × ℝ × ℝ) (W := W_box) (V := VF3) (L := max L_box 0)
      (γ₁ := fun τ => (τ, x_sol τ x s, s_sol τ x s)) (γ₂ := fun τ => (τ, xt τ, st τ))
      (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo))
      ((convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _)))
      (hVF3_cd.mono (hW_box_sub_K.trans hK_box_sub)) (le_max_right _ _) h2pi_pos.le
      (fun p hp => by rw [norm_iteratedFDeriv_one]; exact (hL_box p (hW_box_sub_K hp)).trans (le_max_left _ _))
      (fun τ hτ => by
        dsimp only [W_box]
        have hb := hbox τ hτ
        exact ⟨⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩,
          ⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
          ⟨by linarith [hb.2.2.1.1, has], by linarith [hb.2.2.1.2, hbs]⟩⟩)
      (fun τ hτ => by
        dsimp only [W_box]
        have hb := hbox τ hτ
        exact ⟨⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩,
          ⟨by linarith [hb.2.1.1], by linarith [hb.2.1.2]⟩,
          ⟨by linarith [hb.2.2.2.1, has], by linarith [hb.2.2.2.2, hbs]⟩⟩)
      (fun τ hτ => by
        have ⟨_, _, hdx, hds⟩ := hsol_ode_all τ x s (abs_le.mpr ⟨by linarith [hτ.1, Real.pi_pos], by linarith [hτ.2, Real.pi_pos]⟩) hs_lo_hi
        exact (hasDerivAt_id τ).prodMk (hdx.prodMk hds))
      (fun τ hτ => by
        have ⟨_, hdx, hds⟩ := htr τ hτ
        exact (hasDerivAt_id τ).prodMk (hdx.prodMk hds))
      (by rw [(hsol0 x s hs_lo_hi).1, (hsol0 x s hs_lo_hi).2, hxt0, hst0])
      (2 * Real.pi) ⟨h2pi_pos.le, le_rfl⟩
    exact ⟨(congrArg (fun p => p.2.1) huniq).trans hxt2, (congrArg (fun p => p.2.2) huniq).trans hst2⟩
  -- Prove `hφ_graph_mono` via `BandFlow.flow_3pi_fderiv_bound`!
  have hφ_graph_mono : ∀ θ u, |θ| ≤ 3 * Real.pi →
      0 < deriv (fun w =>
        x_sol θ (2 * Real.pi * w) (h w) +
          I.Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c) u := by
    intro θ u hθ
    let P_x : ℝ → ℝ → ℝ → ℝ := fun τ x s => I.Bφ N s c + I.Rφ N τ x s c
    let P_s : ℝ → ℝ → ℝ → ℝ := fun τ x s => I.Bs N s c + I.Rs N τ x s c
    let ε_fl : ℝ := (R.C_B + R.C_R + 1) * (etaN N) ^ 2
    have hε_fl_nn : 0 ≤ ε_fl := by dsimp only [ε_fl]; have := R.hCB; have := R.hCR; positivity
    have hP_cd : ∀ τ ∈ Icc (-3 * Real.pi) (3 * Real.pi),
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (P_x τ q.1 q.2, P_s τ q.1 q.2)) (Set.univ ×ˢ U_s) := by
      intro τ _
      have hB1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => I.Bφ N q.2 c) (Set.univ ×ˢ U_s) :=
        hBφ_cd.comp (contDiff_snd.prodMk contDiff_const).contDiffOn fun q hq => ⟨hq.2, hc_U⟩
      have hB2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => I.Bs N q.2 c) (Set.univ ×ˢ U_s) :=
        hBs_cd.comp (contDiff_snd.prodMk contDiff_const).contDiffOn fun q hq => ⟨hq.2, hc_U⟩
      have hR1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => I.Rφ N τ q.1 q.2 c) (Set.univ ×ˢ U_s) :=
        hRφ_cd4.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn
          fun q hq => ⟨trivial, trivial, hq.2, hc_U⟩
      have hR2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => I.Rs N τ q.1 q.2 c) (Set.univ ×ˢ U_s) :=
        hRs_cd4.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn
          fun q hq => ⟨trivial, trivial, hq.2, hc_U⟩
      exact (hB1.add hR1).prodMk (hB2.add hR2)
    have hP_bd : ∀ τ ∈ Icc (-3 * Real.pi) (3 * Real.pi), ∀ q ∈ (Set.univ : Set ℝ) ×ˢ U_s, ∀ j ≤ 1,
        ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => (P_x τ z.1 z.2, P_s τ z.1 z.2)) q‖ ≤ ε_fl := by
      intro τ _ q hq j hj
      have hU2_open : IsOpen ((Set.univ : Set ℝ) ×ˢ U_s) := isOpen_univ.prod isOpen_Ioo
      let L_s : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun v => (v.2, 0)
            map_add' := fun a b => by ext <;> simp
            map_smul' := fun r a => by ext <;> simp } 1 fun v => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [one_mul, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Prod.norm_def]
            exact le_max_right _ _
      let L_3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun v => (v.1, v.2, 0)
            map_add' := fun a b => by ext <;> simp
            map_smul' := fun r a => by ext <;> simp } 1 fun v => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hinner : max ‖v.2‖ (0 : ℝ) = ‖v.2‖ := max_eq_left (norm_nonneg _)
            rw [one_mul, Prod.norm_def, Prod.norm_def, norm_zero, hinner, Prod.norm_def]
      have hLs1 : ‖L_s‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have hL31 : ‖L_3‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have hB_slice : ∀ (G : ℝ → ℝ → ℝ) (scale : ℝ),
          ContDiffOn ℝ ∞ (Function.uncurry G) (U_s ×ˢ U_c) →
          ‖iteratedFDeriv ℝ j (Function.uncurry G) (q.2, c)‖ ≤ R.C_B * scale →
          ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => G z.2 c) q‖ ≤ R.C_B * scale := by
        intro G scale hG hGb
        have hsh_o : IsOpen {w : ℝ × ℝ | w + (0, c) ∈ U_s ×ˢ U_c} :=
          (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_id.add continuous_const)
        have hsh_cd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ => Function.uncurry G (w + (0, c)))
            {w | w + (0, c) ∈ U_s ×ˢ U_c} :=
          hG.comp ((contDiff_id.add contDiff_const).contDiffOn (s := {w | w + (0, c) ∈ U_s ×ˢ U_c})) fun _ hw => hw
        have hfun : (fun z : ℝ × ℝ => G z.2 c) =
            (fun w : ℝ × ℝ => Function.uncurry G (w + (0, c))) ∘ L_s := by
          funext z; simp [Function.uncurry, L_s]
        rw [hfun]
        have hmem : L_s q + (0, c) ∈ U_s ×ˢ U_c := by simpa [L_s] using And.intro hq.2 hc_U
        have h1 := norm_iteratedFDeriv_comp_clm_le L_s hLs1 hsh_o hsh_cd hmem j
        have hpt : L_s q + (0, c) = (q.2, c) := by ext <;> simp [L_s]
        rw [iteratedFDeriv_comp_add_right, hpt] at h1
        exact h1.trans hGb
      have hR_slice : ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ) (scale : ℝ),
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
            (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) →
          ‖iteratedFDeriv ℝ j (fun w : ℝ × ℝ × ℝ => G τ w.1 w.2.1 w.2.2) (q.1, q.2, c)‖ ≤ R.C_R * scale →
          ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => G τ z.1 z.2 c) q‖ ≤ R.C_R * scale := by
        intro G scale hG hGb
        let G3 : ℝ × ℝ × ℝ → ℝ := fun w => G τ w.1 w.2.1 w.2.2
        have hG3 : ContDiffOn ℝ ∞ G3 (Set.univ ×ˢ (U_s ×ˢ U_c)) :=
          hG.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ ×ˢ (U_s ×ˢ U_c)))
            fun w hw => ⟨trivial, trivial, hw.2⟩
        have hsh_o : IsOpen {w : ℝ × ℝ × ℝ | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
          (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage (continuous_id.add continuous_const)
        have hsh_cd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c)))
            {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
          hG3.comp ((contDiff_id.add contDiff_const).contDiffOn (s := {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)}))
            fun _ hw => hw
        have hfun : (fun z : ℝ × ℝ => G τ z.1 z.2 c) =
            (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c))) ∘ L_3 := by
          funext z; simp [G3, L_3]
        rw [hfun]
        have hmem : L_3 q + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c) := by simpa [L_3] using And.intro hq.2 hc_U
        have h1 := norm_iteratedFDeriv_comp_clm_le L_3 hL31 hsh_o hsh_cd hmem j
        have hpt : L_3 q + (0, 0, c) = (q.1, q.2, c) := by ext <;> simp [L_3]
        rw [iteratedFDeriv_comp_add_right, hpt] at h1
        exact h1.trans hGb
      have hμ_η2 : muN N ≤ (etaN N) ^ 2 := muN_le_etaN_sq hN1
      have hη7_η2 : (etaN N) ^ 7 ≤ (etaN N) ^ 2 :=
        pow_le_pow_of_le_one hη_pos.le (etaN_le_one hN1) (by omega)
      have hB1_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => I.Bφ N z.2 c) q :=
        (hBφ_cd.comp ((contDiff_snd.prodMk contDiff_const).contDiffOn (s := Set.univ ×ˢ U_s)) fun z hz => ⟨hz.2, hc_U⟩).contDiffAt
          (hU2_open.mem_nhds hq)
      have hB2_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => I.Bs N z.2 c) q :=
        (hBs_cd.comp ((contDiff_snd.prodMk contDiff_const).contDiffOn (s := Set.univ ×ˢ U_s)) fun z hz => ⟨hz.2, hc_U⟩).contDiffAt
          (hU2_open.mem_nhds hq)
      have hR1_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => I.Rφ N τ z.1 z.2 c) q :=
        (hRφ_cd4.comp ((contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn (s := Set.univ ×ˢ U_s))
          fun z hz => ⟨trivial, trivial, hz.2, hc_U⟩).contDiffAt (hU2_open.mem_nhds hq)
      have hR2_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => I.Rs N τ z.1 z.2 c) q :=
        (hRs_cd4.comp ((contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn (s := Set.univ ×ˢ U_s))
          fun z hz => ⟨trivial, trivial, hz.2, hc_U⟩).contDiffAt (hU2_open.mem_nhds hq)
      refine (norm_iteratedFDeriv_prodMk_le (hB1_at.add hR1_at) (hB2_at.add hR2_at) j).trans (max_le ?_ ?_)
      · have hadd : (fun z : ℝ × ℝ => P_x τ z.1 z.2) = (fun z => I.Bφ N z.2 c) + (fun z => I.Rφ N τ z.1 z.2 c) := rfl
        rw [hadd, iteratedFDeriv_add_apply (hB1_at.of_le (WithTop.coe_le_coe.mpr le_top))
          (hR1_at.of_le (WithTop.coe_le_coe.mpr le_top))]
        have h1 := hB_slice (I.Bφ N) ((etaN N) ^ 2) hBφ_cd (hB_bd j (by omega) (q.2, c) ⟨hq.2, hc_U⟩).1
        have h2 := hR_slice (I.Rφ N) ((etaN N) ^ 7) hRφ_cd4 (hΔR_bd τ j (by omega) (q.1, q.2, c) ⟨trivial, hq.2, hc_U⟩).2.2.1
        have htri := norm_add_le (iteratedFDeriv ℝ j (fun z => I.Bφ N z.2 c) q)
          (iteratedFDeriv ℝ j (fun z => I.Rφ N τ z.1 z.2 c) q)
        have h2' : R.C_R * (etaN N) ^ 7 ≤ R.C_R * (etaN N) ^ 2 := mul_le_mul_of_nonneg_left hη7_η2 R.hCR
        have hsq : 0 ≤ (etaN N) ^ 2 := sq_nonneg _
        have hε_eq : ε_fl = R.C_B * (etaN N) ^ 2 + R.C_R * (etaN N) ^ 2 + (etaN N) ^ 2 := by dsimp only [ε_fl]; ring
        linarith only [htri, h1, h2, h2', hsq, hε_eq]
      · have hadd : (fun z : ℝ × ℝ => P_s τ z.1 z.2) = (fun z => I.Bs N z.2 c) + (fun z => I.Rs N τ z.1 z.2 c) := rfl
        rw [hadd, iteratedFDeriv_add_apply (hB2_at.of_le (WithTop.coe_le_coe.mpr le_top))
          (hR2_at.of_le (WithTop.coe_le_coe.mpr le_top))]
        have h1 := hB_slice (I.Bs N) (muN N) hBs_cd (hB_bd j (by omega) (q.2, c) ⟨hq.2, hc_U⟩).2
        have h2 := hR_slice (I.Rs N) ((etaN N) ^ 7) hRs_cd4 (hΔR_bd τ j (by omega) (q.1, q.2, c) ⟨trivial, hq.2, hc_U⟩).2.2.2
        have htri := norm_add_le (iteratedFDeriv ℝ j (fun z => I.Bs N z.2 c) q)
          (iteratedFDeriv ℝ j (fun z => I.Rs N τ z.1 z.2 c) q)
        have h1' : R.C_B * muN N ≤ R.C_B * (etaN N) ^ 2 := mul_le_mul_of_nonneg_left hμ_η2 (by linarith [R.hCB])
        have h2' : R.C_R * (etaN N) ^ 7 ≤ R.C_R * (etaN N) ^ 2 := mul_le_mul_of_nonneg_left hη7_η2 R.hCR
        have hsq : 0 ≤ (etaN N) ^ 2 := sq_nonneg _
        have hε_eq : ε_fl = R.C_B * (etaN N) ^ 2 + R.C_R * (etaN N) ^ 2 + (etaN N) ^ 2 := by dsimp only [ε_fl]; ring
        linarith only [htri, h1, h1', h2, h2', hsq, hε_eq]
    have hhu_mem : h u ∈ Ioo s_lo s_hi := by
      have hw := M.fixedGraph.2.2.1 u
      exact ⟨lt_of_lt_of_le hs_lo_lt (by dsimp only [s₁, h, d₀]; linarith [hw.1]),
             lt_of_le_of_lt (by dsimp only [s₂, h, d₀]; linarith [hw.2]) hs₂_lt⟩
    have hfd_sol := hflow_fd (s_outer_lo := I.s₀ - I.δ) (s_lo := s_lo) (s_hi := s_hi) (s_outer_hi := I.s₀ + I.δ)
      (ω₀ := 2 * (N : ℝ)) (ε := ε_fl) (τ_ext := τ_ext)
      (by dsimp only [s_lo]; linarith [I.hδ]) (by dsimp only [s_lo, s_hi]; linarith [I.hδ])
      (by dsimp only [s_hi]; linarith [I.hδ]) hε_fl_nn h14 hτ_ext hP_cd hP_bd
      ((hx_cd.prodMk hs_cd).mono fun p hp => ⟨hp.1, hp.2.2⟩) hsol0
      (fun τ x' s' hτ' hs' => by
        have ⟨h1, _, h2, h3⟩ := hsol_ode_all τ x' s' hτ' hs'
        exact ⟨h1, by simpa [V_x, P_x, add_assoc] using h2, h3⟩)
      θ (2 * Real.pi * u) (h u) hθ hhu_mem
    -- Apply chain rule to `w ↦ (x_sol θ (2π w) (h w), s_sol θ (2π w) (h w))` and `+ Δφ`!
    set x_u := x_sol θ (2 * Real.pi * u) (h u)
    set s_u := s_sol θ (2 * Real.pi * u) (h u)
    have hsu_U : s_u ∈ U_s := (hsol_ode_all θ (2 * Real.pi * u) (h u) hθ hhu_mem).1
    have hh_cd : ContDiff ℝ ∞ h := contDiff_const.add hfix_smooth
    have hdh_bd : |deriv h u| ≤ C_48 * (muN N) ^ 2 := by
      have h1 : deriv h u = deriv M.fixedGraph.1 u := by
        have hd : HasDerivAt h (deriv M.fixedGraph.1 u) u :=
          (hfix_smooth.differentiable (by simp) u).hasDerivAt.const_add (R.s_star N c)
        exact hd.deriv
      rw [h1]; simpa [iteratedDeriv_one] using hM_c48 1 (by omega) u
    have hdom3_o : IsOpen {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ∧ p.2.2 ∈ Ioo s_lo s_hi} :=
      (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
    have hpt_m : (θ, 2 * Real.pi * u, h u) ∈
        {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ∧ p.2.2 ∈ Ioo s_lo s_hi} :=
      ⟨⟨by linarith [(abs_le.mp hθ).1], by linarith [(abs_le.mp hθ).2]⟩, hhu_mem⟩
    have hsol_diff_at : DifferentiableAt ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) (2 * Real.pi * u, h u) :=
      (((hx_cd.prodMk hs_cd).contDiffAt (hdom3_o.mem_nhds hpt_m)).comp (2 * Real.pi * u, h u)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hlin_diff_at : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1 + (2 * (N : ℝ) + q.2) * θ, q.2)) (2 * Real.pi * u, h u) :=
      ((differentiableAt_fst.add ((differentiableAt_const _ |>.add differentiableAt_snd).mul_const θ)).prodMk differentiableAt_snd)
    let v : ℝ × ℝ := (2 * Real.pi, deriv h u)
    have h2pi_hd : HasDerivAt (fun w => 2 * Real.pi * w) (2 * Real.pi) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi)
    have hpair_hd : HasDerivAt (fun w => (2 * Real.pi * w, h w)) v u :=
      h2pi_hd.prodMk (hh_cd.differentiable (by simp) u).hasDerivAt
    have hxs_hd : HasDerivAt (fun w => (x_sol θ (2 * Real.pi * w) (h w), s_sol θ (2 * Real.pi * w) (h w)))
        (fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) (2 * Real.pi * u, h u) v) u :=
      hsol_diff_at.hasFDerivAt.comp_hasDerivAt u hpair_hd
    set dx := (fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) (2 * Real.pi * u, h u) v).1
    set ds := (fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) (2 * Real.pi * u, h u) v).2
    have hlin_val : fderiv ℝ (fun q : ℝ × ℝ => (q.1 + (2 * (N : ℝ) + q.2) * θ, q.2)) (2 * Real.pi * u, h u) v =
        (2 * Real.pi + deriv h u * θ, deriv h u) := by
      have hd1 : HasDerivAt (fun w => 2 * Real.pi * w + (2 * (N : ℝ) + h w) * θ) (2 * Real.pi + deriv h u * θ) u := by
        have hb : HasDerivAt (fun w => (2 * (N : ℝ) + h w) * θ) (deriv h u * θ) u :=
          ((hh_cd.differentiable (by simp) u).hasDerivAt.const_add (2 * (N : ℝ))).mul_const θ
        exact h2pi_hd.add hb
      have hd2 : HasDerivAt (fun w => (2 * Real.pi * w + (2 * (N : ℝ) + h w) * θ, h w))
          (2 * Real.pi + deriv h u * θ, deriv h u) u := hd1.prodMk (hh_cd.differentiable (by simp) u).hasDerivAt
      have hcomp := hlin_diff_at.hasFDerivAt.comp_hasDerivAt u hpair_hd
      exact hcomp.unique hd2
    have hv_norm : ‖v‖ ≤ 2 * Real.pi := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h2pi_pos]
      have hdh1 : |deriv h u| ≤ 1 := hdh_bd.trans (by nlinarith [h16, Real.pi_pos])
      exact max_le le_rfl (hdh1.trans (by linarith [Real.pi_gt_three]))
    have hdiff_v : ‖(dx - (2 * Real.pi + deriv h u * θ), ds - deriv h u)‖ ≤ (1 / 4) * (2 * Real.pi) := by
      have hsub_fd : fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2 - (q.1 + (2 * (N : ℝ) + q.2) * θ), s_sol θ q.1 q.2 - q.2))
          (2 * Real.pi * u, h u) v = (dx - (2 * Real.pi + deriv h u * θ), ds - deriv h u) := by
        have h1 := (hsol_diff_at.hasFDerivAt.sub hlin_diff_at.hasFDerivAt).fderiv
        have hsub_eq : (fun q : ℝ × ℝ => (x_sol θ q.1 q.2 - (q.1 + (2 * (N : ℝ) + q.2) * θ), s_sol θ q.1 q.2 - q.2)) =
            (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) -
            (fun q : ℝ × ℝ => (q.1 + (2 * (N : ℝ) + q.2) * θ, q.2)) := rfl
        rw [hsub_eq, h1]
        change fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2, s_sol θ q.1 q.2)) (2 * Real.pi * u, h u) v -
          fderiv ℝ (fun q : ℝ × ℝ => (q.1 + (2 * (N : ℝ) + q.2) * θ, q.2)) (2 * Real.pi * u, h u) v = _
        rw [hlin_val]; ext <;> rfl
      rw [← hsub_fd]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul (hfd_sol.trans h15) hv_norm (norm_nonneg v) (by norm_num))
    have hdx_err : |dx - (2 * Real.pi + deriv h u * θ)| ≤ (1 / 4) * (2 * Real.pi) := by
      have : |dx - (2 * Real.pi + deriv h u * θ)| ≤ ‖(dx - (2 * Real.pi + deriv h u * θ), ds - deriv h u)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      exact this.trans hdiff_v
    have hds_err : |ds - deriv h u| ≤ (1 / 4) * (2 * Real.pi) := by
      have : |ds - deriv h u| ≤ ‖(dx - (2 * Real.pi + deriv h u * θ), ds - deriv h u)‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      exact this.trans hdiff_v
    -- Now differentiate `Δφ N θ (x_sol ...) (s_sol ...) c` via `fderiv`!
    have hΔφ_cd2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (Set.univ ×ˢ U_s) :=
      hΔφ_cd4.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn
        fun q hq => ⟨trivial, trivial, hq.2, hc_U⟩
    have hΔφ_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (x_u, s_u) :=
      (hΔφ_cd2.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hsu_U⟩)).differentiableAt (by simp)
    have hΔφ_norm : ‖fderiv ℝ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (x_u, s_u)‖ ≤ 1 / 8 := by
      let L_3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun v => (v.1, v.2, 0)
            map_add' := fun a b => by ext <;> simp
            map_smul' := fun r a => by ext <;> simp } 1 fun v => by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hinner : max ‖v.2‖ (0 : ℝ) = ‖v.2‖ := max_eq_left (norm_nonneg _)
            rw [one_mul, Prod.norm_def, Prod.norm_def, norm_zero, hinner, Prod.norm_def]
      let G3 : ℝ × ℝ × ℝ → ℝ := fun w => I.Δφ N θ w.1 w.2.1 w.2.2
      have hG3 : ContDiffOn ℝ ∞ G3 (Set.univ ×ˢ (U_s ×ˢ U_c)) :=
        hΔφ_cd4.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ ×ˢ (U_s ×ˢ U_c)))
          fun w hw => ⟨trivial, trivial, hw.2⟩
      have hsh_o : IsOpen {w : ℝ × ℝ × ℝ | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
        (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage (continuous_id.add continuous_const)
      have hsh_cd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c)))
          {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
        hG3.comp ((contDiff_id.add contDiff_const).contDiffOn (s := {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)}))
          fun _ hw => hw
      have hfun : (fun z : ℝ × ℝ => I.Δφ N θ z.1 z.2 c) =
          (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c))) ∘ L_3 := by
        funext z; simp [G3, L_3]
      rw [hfun, ← norm_iteratedFDeriv_one]
      have hmem : L_3 (x_u, s_u) + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c) := by simpa [L_3] using And.intro hsu_U hc_U
      have h1 := norm_iteratedFDeriv_comp_clm_le L_3 (LinearMap.mkContinuous_norm_le _ zero_le_one _)
        hsh_o hsh_cd hmem 1
      have hpt : L_3 (x_u, s_u) + (0, 0, c) = (x_u, s_u, c) := by ext <;> simp [L_3]
      rw [iteratedFDeriv_comp_add_right, hpt] at h1
      have h2 : ‖iteratedFDeriv ℝ 1 G3 (x_u, s_u, c)‖ ≤ R.C_Δ * etaN N :=
        (hΔR_bd θ 1 (by omega) (x_u, s_u, c) ⟨trivial, hsu_U, hc_U⟩).1
      exact (h1.trans h2).trans (h11.trans (min_le_left _ _))
    have hcomp_Δφ : HasDerivAt (fun w =>
        I.Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c)
        (fderiv ℝ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (x_u, s_u) (dx, ds)) u := by
      have h1 := hΔφ_diff.hasFDerivAt.comp_hasDerivAt u hxs_hd
      simpa [Function.comp_def, dx, ds] using h1
    have htot_hd : HasDerivAt (fun w =>
        x_sol θ (2 * Real.pi * w) (h w) +
          I.Δφ N θ (x_sol θ (2 * Real.pi * w) (h w)) (s_sol θ (2 * Real.pi * w) (h w)) c)
        (dx + fderiv ℝ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (x_u, s_u) (dx, ds)) u :=
      (hasDerivAt_fst hxs_hd).add hcomp_Δφ
    rw [htot_hd.deriv]
    have hdh_θ : |deriv h u * θ| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |deriv h u| * |θ| ≤ (C_48 * (muN N) ^ 2) * (3 * Real.pi) :=
            mul_le_mul hdh_bd hθ (abs_nonneg _) (by positivity)
        _ ≤ (3 * Real.pi + 1) * (C_48 * (muN N) ^ 2) := by nlinarith [hC48_pos, sq_nonneg (muN N)]
        _ ≤ 1 / 4 := h16
    have hdh_le : |deriv h u| ≤ 1 / 4 := by nlinarith [hdh_bd, h16, Real.pi_pos, hC48_pos, sq_nonneg (muN N)]
    have hdx_lo : (3 / 4) * (2 * Real.pi) - 1 / 4 ≤ dx := by
      linarith [(abs_le.mp hdx_err).1, (abs_le.mp hdh_θ).1]
    have hdx_abs : |dx| ≤ (5 / 4) * (2 * Real.pi) + 1 / 4 := by
      have h1 := abs_le.mp hdx_err; have h2 := abs_le.mp hdh_θ
      rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]
    have hds_abs : |ds| ≤ (1 / 4) * (2 * Real.pi) + 1 / 4 := by
      have h1 := abs_le.mp hds_err; have h2 := abs_le.mp hdh_le
      rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]
    have hΔ_term : |fderiv ℝ (fun q : ℝ × ℝ => I.Δφ N θ q.1 q.2 c) (x_u, s_u) (dx, ds)| ≤
        (1 / 8) * ((5 / 4) * (2 * Real.pi) + 1 / 4) := by
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ (dx, ds)).trans ?_
      have hnorm_ds : ‖(dx, ds)‖ ≤ (5 / 4) * (2 * Real.pi) + 1 / 4 := by
        rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_le hdx_abs (hds_abs.trans (by linarith [Real.pi_gt_three]))
      exact mul_le_mul hΔφ_norm hnorm_ds (norm_nonneg _) (by norm_num)
    linarith [(abs_le.mp hΔ_term).1, hdx_lo, Real.pi_gt_three]
  have hδs_le : δ_s ≤ d₀ / 16 := h11.trans (min_le_right _ _)
  have hs_lo_δ : s_lo + δ_s < s₁ := by
    have hss := (hss_prop c hc).1
    dsimp only [s_lo, s₁, d₀] at hδs_le ⊢; linarith [hss.1, R.hδs_le, I.hδ]
  have hs_hi_δ : s₂ < s_hi - δ_s := by
    have hss := (hss_prop c hc).1
    dsimp only [s_hi, s₂, d₀] at hδs_le ⊢; linarith [hss.2, R.hδs_le, I.hδ]
  -- Package everything into `dioph_data`!
  refine ⟨s₁, s₂, δ_s, max (M.contrRate : ℝ) (1 / 2), x_sol, s_sol, h, H,
    hs_lo_δ, hs₁_lt, hs_hi_δ, hδs_nn, hq_pos, hq_lt1, ?_, ?_, ?_, ?_, hsol0, ?_, ?_, ?_,
    contDiff_const.add hfix_smooth, fun u => by simp [h, M.fixedGraph.2.1 u], ?_, ?_, ?_,
    hφ_graph_mono, ?_, hH_cd, hH_per, hH_pos, ?_⟩
  · -- `Δφ, Δs` `1/4`-Lipschitz on `Icc s₁ s₂`
    intro θ x₁ s₁' x₂ s₂' hs₁' hs₂'
    have hconv : Convex ℝ ((Set.univ : Set ℝ) ×ˢ Icc s₁ s₂) := convex_univ.prod (convex_Icc _ _)
    have hsub_U : ∀ s' ∈ Icc s₁ s₂, s' ∈ U_s := fun s' hs' =>
      ⟨by dsimp only [s_lo] at hs_lo_lt; linarith [hs_lo_lt, hs'.1, I.hδ],
       by dsimp only [s_hi] at hs₂_lt; linarith [hs₂_lt, hs'.2, I.hδ]⟩
    have hlip_gen : ∀ (G : ℝ → ℝ → ℝ → ℝ → ℝ),
        ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2.1 p.2.2.2)
          (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) →
        (∀ q ∈ (Set.univ : Set ℝ) ×ˢ U_s,
          ‖iteratedFDeriv ℝ 1 (fun w : ℝ × ℝ × ℝ => G θ w.1 w.2.1 w.2.2) (q.1, q.2, c)‖ ≤ R.C_Δ * etaN N) →
        |G θ x₁ s₁' c - G θ x₂ s₂' c| ≤ (1 / 4 : ℝ) * (|x₁ - x₂| + |s₁' - s₂'|) := by
      intro G hG hGb
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun q : ℝ × ℝ => G θ q.1 q.2 c)
        (s := (Set.univ : Set ℝ) ×ˢ Icc s₁ s₂) (C := 1 / 8)
        (fun q hq => ((hG.comp ((contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).contDiffOn (s := Set.univ ×ˢ U_s))
          fun z hz => ⟨trivial, trivial, hz.2, hc_U⟩).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨trivial, hsub_U q.2 hq.2⟩)).differentiableAt (by simp))
        (fun q hq => by
          let L_3 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
            LinearMap.mkContinuous
              { toFun := fun v => (v.1, v.2, 0)
                map_add' := fun a b => by ext <;> simp
                map_smul' := fun r a => by ext <;> simp } 1 fun v => by
                dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
                have hinner : max ‖v.2‖ (0 : ℝ) = ‖v.2‖ := max_eq_left (norm_nonneg _)
                rw [one_mul, Prod.norm_def, Prod.norm_def, norm_zero, hinner, Prod.norm_def]
          let G3 : ℝ × ℝ × ℝ → ℝ := fun w => G θ w.1 w.2.1 w.2.2
          have hG3 : ContDiffOn ℝ ∞ G3 (Set.univ ×ˢ (U_s ×ˢ U_c)) :=
            hG.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Set.univ ×ˢ (U_s ×ˢ U_c)))
              fun w hw => ⟨trivial, trivial, hw.2⟩
          have hsh_o : IsOpen {w : ℝ × ℝ × ℝ | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
            (isOpen_univ.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage (continuous_id.add continuous_const)
          have hsh_cd : ContDiffOn ℝ ∞ (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c)))
              {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)} :=
            hG3.comp ((contDiff_id.add contDiff_const).contDiffOn (s := {w | w + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c)}))
              fun _ hw => hw
          have hfun : (fun z : ℝ × ℝ => G θ z.1 z.2 c) =
              (fun w : ℝ × ℝ × ℝ => G3 (w + (0, 0, c))) ∘ L_3 := by
            funext z; simp [G3, L_3]
          rw [hfun, ← norm_iteratedFDeriv_one]
          have hmem : L_3 q + (0, 0, c) ∈ Set.univ ×ˢ (U_s ×ˢ U_c) := by
            simpa [L_3] using And.intro (hsub_U q.2 hq.2) hc_U
          have h1 := norm_iteratedFDeriv_comp_clm_le L_3 (LinearMap.mkContinuous_norm_le _ zero_le_one _)
            hsh_o hsh_cd hmem 1
          have hpt : L_3 q + (0, 0, c) = (q.1, q.2, c) := by ext <;> simp [L_3]
          rw [iteratedFDeriv_comp_add_right, hpt] at h1
          exact (h1.trans (hGb q ⟨trivial, hsub_U q.2 hq.2⟩)).trans (h11.trans (min_le_left _ _)))
        hconv (x := (x₂, s₂')) (y := (x₁, s₁')) ⟨trivial, hs₂'⟩ ⟨trivial, hs₁'⟩
      rw [Real.norm_eq_abs, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      have hmax : max |x₁ - x₂| |s₁' - s₂'| ≤ |x₁ - x₂| + |s₁' - s₂'| :=
        max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
      linarith [hmvt, abs_nonneg (x₁ - x₂), abs_nonneg (s₁' - s₂')]
    exact ⟨hlip_gen (I.Δφ N) hΔφ_cd4 fun q hq => (hΔR_bd θ 1 (by omega) (q.1, q.2, c) ⟨trivial, hq.2, hc_U⟩).1,
           hlip_gen (I.Δs N) hΔs_cd4 fun q hq => (hΔR_bd θ 1 (by omega) (q.1, q.2, c) ⟨trivial, hq.2, hc_U⟩).2.1⟩
  · intro θ x s hs
    have hsU : s ∈ U_s := ⟨by dsimp only [s_lo] at hs; linarith [hs.1, I.hδ],
      by dsimp only [s_hi] at hs; linarith [hs.2, I.hδ]⟩
    have h0 := (hΔR_bd θ 0 (by omega) (x, s, c) ⟨trivial, hsU, hc_U⟩).2.1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    exact h0
  · exact hx_cd.mono fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  · exact hs_cd.mono fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  · intro θ x₀ s₀' hθ hs₀'
    have hs_lh : s₀' ∈ Ioo s_lo s_hi := ⟨lt_of_lt_of_le hs_lo_lt hs₀'.1, lt_of_le_of_lt hs₀'.2 hs₂_lt⟩
    have hdiff := (hsol_ode_all θ x₀ s₀' hθ hs_lh).2.1
    have hbd : |θ| * M_s < d₀ / 8 :=
      (mul_le_mul_of_nonneg_right hθ hMs_pos.le).trans_lt (lt_of_lt_of_le h12 (min_le_right _ _))
    have h1 := abs_le.mp (hdiff.trans hbd.le)
    have hss := (hss_prop c hc).1
    exact ⟨by dsimp only [s_lo, s₁, d₀] at hs₀' hδs_le h1 ⊢; linarith [hs₀'.1, h1.1, hss.1, R.hδs_le, I.hδ],
           by dsimp only [s_hi, s₂, d₀] at hs₀' hδs_le h1 ⊢; linarith [hs₀'.2, h1.2, hss.2, R.hδs_le, I.hδ]⟩
  · intro x₀ s₀' hs₀' θ hθ
    have hs_lh : s₀' ∈ Ioo s_lo s_hi := ⟨lt_of_lt_of_le hs_lo_lt hs₀'.1, lt_of_le_of_lt hs₀'.2 hs₂_lt⟩
    exact ⟨(hsol_ode_all θ x₀ s₀' hθ hs_lh).2.2.1, (hsol_ode_all θ x₀ s₀' hθ hs_lh).2.2.2⟩
  · intro θ x₀ s₀' hθ hs₀'
    have hs_lh : s₀' ∈ Ioo s_lo s_hi := ⟨lt_of_lt_of_le hs_lo_lt hs₀'.1, lt_of_le_of_lt hs₀'.2 hs₂_lt⟩
    exact hsol_equiv_all θ x₀ s₀' hθ hs_lh
  · intro u
    have hw0 : |M.fixedGraph.1 u| ≤ C_48 * (muN N) ^ 2 := by
      simpa [iteratedDeriv_zero] using hM_c48 0 (by omega) u
    have hw : |M.fixedGraph.1 u| < d₀ / 8 := hw0.trans_lt h13
    have h1 := abs_lt.mp hw
    exact ⟨by dsimp only [h, s₁]; linarith, by dsimp only [h, s₂]; linarith⟩
  · intro θ u hθ
    have hw0 : |M.fixedGraph.1 u| ≤ C_48 * (muN N) ^ 2 := by
      simpa [iteratedDeriv_zero] using hM_c48 0 (by omega) u
    have hw : |M.fixedGraph.1 u| < d₀ / 8 := hw0.trans_lt h13
    have hhu_lh : h u ∈ Ioo s_lo s_hi :=
      ⟨by dsimp only [h, s_lo, s₁] at hs_lo_lt ⊢; have := (abs_lt.mp hw).1; linarith,
       by dsimp only [h, s_hi, s₂] at hs₂_lt ⊢; have := (abs_lt.mp hw).2; linarith⟩
    have hdiff := (hsol_ode_all θ (2 * Real.pi * u) (h u) hθ hhu_lh).2.1
    have hbd : |θ| * M_s < d₀ / 8 :=
      (mul_le_mul_of_nonneg_right hθ hMs_pos.le).trans_lt (lt_of_lt_of_le h12 (min_le_right _ _))
    have hδs_le' : δ_s ≤ d₀ / 16 := h11.trans (min_le_right _ _)
    have h1 := abs_le.mp (hdiff.trans hbd.le)
    have h2 := abs_lt.mp hw
    exact ⟨by dsimp only [s₁, h, d₀] at h1 h2 hδs_le' ⊢; linarith,
           by dsimp only [s₂, h, d₀] at h1 h2 hδs_le' ⊢; linarith⟩
  · intro u
    have hw : M.fixedGraph.1 u ∈ Icc (-d₀) d₀ := M.fixedGraph.2.2.1 u
    have hw_o : M.fixedGraph.1 u ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hhu : h u ∈ Icc s₁ s₂ := ⟨by dsimp only [h, s₁]; linarith [hw.1], by dsimp only [h, s₂]; linarith [hw.2]⟩
    have heq := hsol_2pi_eq (2 * Real.pi * u) (h u) hhu
    rw [heq.1, heq.2]
    have hinv := M.fixedGraph_invariant u
    rw [hMX u (M.fixedGraph.1 u) hw_o, hMS u (M.fixedGraph.1 u) hw_o] at hinv
    have hper_int : ∀ (v : ℝ) (k : ℤ), M.fixedGraph.1 (v + (k : ℝ)) = M.fixedGraph.1 v := fun v k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show v + ((m + 1 : ℤ) : ℝ) = (v + ((m : ℤ) : ℝ)) + 1 by push_cast; ring, M.fixedGraph.2.1, ih]
      | pred m ih =>
        have h1 := M.fixedGraph.2.1 (v + ((-(m : ℤ) - 1 : ℤ) : ℝ))
        rw [show v + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = v + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring] at h1
        exact h1.symm.trans ih
    have hper_2N := hper_int (R.X_ret N (2 * Real.pi * u) (h u) c / (2 * Real.pi)) (-(2 * (N : ℤ)))
    push_cast at hper_2N
    rw [show R.X_ret N (2 * Real.pi * u) (h u) c / (2 * Real.pi) + -(2 * (N : ℝ)) =
        R.X_ret N (2 * Real.pi * u) (h u) c / (2 * Real.pi) - 2 * (N : ℝ) by ring] at hper_2N
    dsimp only [h] at hinv ⊢
    rw [hper_2N] at hinv
    linarith
  · intro u s hs
    set w := s - R.s_star N c
    have hw : w ∈ Icc (-d₀) d₀ := ⟨by dsimp only [w, s₁] at hs ⊢; linarith [hs.1], by dsimp only [w, s₂] at hs ⊢; linarith [hs.2]⟩
    have hw_o : w ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hsw : R.s_star N c + w = s := by dsimp only [w]; ring
    have heq := hsol_2pi_eq (2 * Real.pi * u) s hs
    rw [heq.1, heq.2]
    have hmem_S := M.S_mem u w hw
    rw [hMS u w hw_o, hsw] at hmem_S
    have hattr := M.strip_attraction u hw
    rw [hMS u w hw_o, hMX u w hw_o, hsw] at hattr
    have hper_int : ∀ (v : ℝ) (k : ℤ), M.fixedGraph.1 (v + (k : ℝ)) = M.fixedGraph.1 v := fun v k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show v + ((m + 1 : ℤ) : ℝ) = (v + ((m : ℤ) : ℝ)) + 1 by push_cast; ring, M.fixedGraph.2.1, ih]
      | pred m ih =>
        have h1 := M.fixedGraph.2.1 (v + ((-(m : ℤ) - 1 : ℤ) : ℝ))
        rw [show v + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = v + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring] at h1
        exact h1.symm.trans ih
    have hper_2N := hper_int (R.X_ret N (2 * Real.pi * u) s c / (2 * Real.pi)) (-(2 * (N : ℤ)))
    push_cast at hper_2N
    rw [show R.X_ret N (2 * Real.pi * u) s c / (2 * Real.pi) + -(2 * (N : ℝ)) =
        R.X_ret N (2 * Real.pi * u) s c / (2 * Real.pi) - 2 * (N : ℝ) by ring] at hper_2N
    rw [hper_2N] at hattr
    constructor
    · exact ⟨by dsimp only [s₁, d₀]; linarith [hmem_S.1], by dsimp only [s₂, d₀]; linarith [hmem_S.2]⟩
    · have h1 : R.S_ret N (2 * Real.pi * u) s c - h (R.X_ret N (2 * Real.pi * u) s c / (2 * Real.pi)) =
          R.S_ret N (2 * Real.pi * u) s c - R.s_star N c - M.fixedGraph.1 (R.X_ret N (2 * Real.pi * u) s c / (2 * Real.pi)) := by
        dsimp only [h]; ring
      have h2 : s - h u = w - M.fixedGraph.1 u := by dsimp only [w, h]; ring
      rw [h1, h2]
      exact hattr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · intro u
    have hw : M.fixedGraph.1 (H u) ∈ Icc (-d₀) d₀ := M.fixedGraph.2.2.1 (H u)
    have hw_o : M.fixedGraph.1 (H u) ∈ Ioo (-2 * d₀) (2 * d₀) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
    have hhu : h (H u) ∈ Icc s₁ s₂ := ⟨by dsimp only [h, s₁]; linarith [hw.1], by dsimp only [h, s₂]; linarith [hw.2]⟩
    have heq := hsol_2pi_eq (2 * Real.pi * H u) (h (H u)) hhu
    rw [heq.1]
    have hc1 := hH_conj u
    rw [hMX (H u) (M.fixedGraph.1 (H u)) hw_o] at hc1
    have hH_add_int : ∀ (v : ℝ) (k : ℤ), H (v + (k : ℝ)) = H v + (k : ℝ) := fun v k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [show v + ((m + 1 : ℤ) : ℝ) = (v + ((m : ℤ) : ℝ)) + 1 by push_cast; ring, hH_per, ih]; push_cast; ring
      | pred m ih =>
        have h1 := hH_per (v + ((-(m : ℤ) - 1 : ℤ) : ℝ))
        rw [show v + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = v + ((-(m : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h1
        push_cast at h1 ⊢; linarith
    have hα_def : α_val = (stripBaseLift M).transNum + ((2 * (N : ℤ) : ℤ) : ℝ) := by
      rw [hα_eq]; push_cast; ring
    rw [hα_def, ← add_assoc, hH_add_int]
    push_cast
    dsimp only [h] at hc1 ⊢
    linarith


set_option maxHeartbeats 800000 in
/-- **Main Unified Band Assembly Theorem:**
Every `I : BandInput` produces a complete `BandOutput I`. -/
theorem abstract_band_assembly (I : BandInput) : Nonempty (BandOutput I) := by
  classical
  obtain ⟨R⟩ := build_bandReturnData I
  set d₀ : ℝ := R.δ_s_lim / 2
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; linarith [R.hδs_pos]
  set b₀ : ℝ := R.b_lo / 2
  have hb₀_pos : 0 < b₀ := by dsimp only [b₀]; linarith [R.hblo_pos]
  -- Uniform `C^{49}` constant `C₀` for `U_shifted, V, e_sc, f_sc`:
  set C_U_bd : ℝ := 3 + R.C_Ω
  set C_ef_bd : ℝ := (2 * Real.pi) ^ 49 * R.C_err_ode + 1
  set C₀ : ℝ := max (max C_U_bd R.C_F_bd) C_ef_bd
  have hC₀_pos : 0 < C₀ := by
    have hce : 0 < C_ef_bd := by
      dsimp only [C_ef_bd]
      have h1 : 0 ≤ (2 * Real.pi) ^ 49 := by positivity
      nlinarith [R.hCerr_ode]
    exact lt_of_lt_of_le hce (le_max_right _ _)
  have hC₀_ge_U : C_U_bd ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀_ge_F : R.C_F_bd ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₀_ge_ef : C_ef_bd ≤ C₀ := le_max_right _ _
  -- Obtain `ParameterTuning.centered_strip_Cinfty_of_dioph` constants!
  obtain ⟨μ_min, M_min, C_lin, C_g0, C_48, hμ_min_pos, hM_min_ge2, hClin_pos, hCg0_pos, hC48_pos,
    hcenter_all⟩ := centered_strip_Cinfty_of_dioph hd₀_pos hb₀_pos hC₀_pos
  -- Obtain `BandFlow.flow_3pi_fderiv_bound` constant!
  obtain ⟨C_fl, hCfl_pos, hflow_fd⟩ := flow_3pi_fderiv_bound
  -- Shorthand domains & constants:
  set U_s := Ioo (I.s₀ - I.δ) (I.s₀ + I.δ)
  set U_c := Ioo (I.c₀ - I.δ) (I.c₀ + I.δ)
  set U_s' := Ioo (I.s₀ - 5 * I.δ / 8) (I.s₀ + 5 * I.δ / 8)
  set U_c' := Ioo (I.c₀ - 3 * I.δ / 4) (I.c₀ + 3 * I.δ / 4)
  set l_s : ℝ := (|I.a_c| / 2) / (2 * R.b_hi)
  set u_s : ℝ := (2 * |I.a_c|) / (R.b_lo / 2)
  have hl_s_pos : 0 < l_s := by
    have ha : 0 < |I.a_c| := abs_pos.mpr I.ha_c_ne
    have hbh : 0 < R.b_hi := lt_of_lt_of_le R.hblo_pos R.hbhi_ge
    dsimp only [l_s]; positivity
  have hu_s_pos : 0 < u_s := by
    have ha : 0 < |I.a_c| := abs_pos.mpr I.ha_c_ne
    dsimp only [u_s]; positivity
  set C_X : ℝ := 2 + R.C_Ω
  have hCX_pos : 0 < C_X := by dsimp only [C_X]; linarith [R.hCΩ]
  -- Choose `N_band ≥ R.N_ret` large enough for EVERY asymptotic inequality at once!
  have hN_large : ∃ N_b : ℕ, R.N_ret ≤ N_b ∧
      ∀ N ≥ N_b,
        let μ := muN N
        let η := etaN N
        let ρ := (2 * (N : ℝ))⁻¹
        μ ≤ μ_min ∧
        M_min ≤ (N : ℝ) ^ 2 ∧
        C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ) ≤ 1 / 2 ∧
        -- StripMap inequalities:
        (2 * Real.pi * R.C_err_ode) * η ^ 7 + C_X * μ ^ 2 < 1 / 2 ∧
        (2 * Real.pi * R.C_err_ode) * ρ * (1 + μ ^ 2) + C_X * μ ≤ R.b_lo / 3 ∧
        (2 * R.b_hi) * μ ≤ 1 / 2 ∧
        (R.C_err_ode * η ^ 7) ≤ (R.b_lo / 6) * μ * (d₀ / 2) ∧
        (R.C_err_ode * η ^ 7) ≤ (R.b_lo / 6) * μ ∧
        R.C_F_bd * μ + R.C_err_ode * η ^ 7 ≤ d₀ / 2 ∧
        C_X * μ ≤ R.b_lo / 12 ∧
        -- `β` bi-Lipschitz margin:
        R.C_Ω * (μ + η ^ 2) * (u_s + 1) ≤ l_s / 2 ∧
        -- Flow & `Δφ, Δs` margins for `CollarSuspension`:
        R.C_Δ * η ≤ min (1 / 8) (d₀ / 16) ∧
        3 * Real.pi * (R.C_B * μ + R.C_R * η ^ 7) < min (I.δ / 8) (d₀ / 8) ∧
        C_48 * μ ^ 2 < d₀ / 8 ∧
        (R.C_B + R.C_R + 1) * η ^ 2 ≤ 1 ∧
        C_fl * ((R.C_B + R.C_R + 1) * η ^ 2) ≤ 1 / 4 ∧
        (3 * Real.pi + 1) * (C_48 * μ ^ 2) ≤ 1 / 4 := by
    have ht_ρ : Tendsto (fun N : ℕ => (2 * (N : ℝ))⁻¹) atTop (nhds 0) :=
      Tendsto.inv_tendsto_atTop ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop zero_lt_two)
    have ht_Nsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    have ht_N30 : Tendsto (fun N : ℕ => C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ) ^ 2) ^ (-15 : ℝ)) atTop (nhds 0) := by
        have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 15)).comp ht_Nsq
        simpa [Function.comp_def] using this
      simpa using h1.const_mul C_lin
    have h1 : ∀ᶠ N : ℕ in atTop, muN N ≤ μ_min :=
      tendsto_muN.eventually (Iic_mem_nhds hμ_min_pos)
    have h2 : ∀ᶠ N : ℕ in atTop, M_min ≤ (N : ℝ) ^ 2 :=
      ht_Nsq.eventually (Filter.eventually_ge_atTop M_min)
    have h3 : ∀ᶠ N : ℕ in atTop, C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ) ≤ 1 / 2 :=
      ht_N30.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h4 : ∀ᶠ N : ℕ in atTop, (2 * Real.pi * R.C_err_ode) * (etaN N) ^ 7 + C_X * (muN N) ^ 2 < 1 / 2 := by
      have ht : Tendsto (fun N : ℕ => (2 * Real.pi * R.C_err_ode) * (etaN N) ^ 7 + C_X * (muN N) ^ 2) atTop (nhds 0) := by
        have ha : Tendsto (fun N : ℕ => (2 * Real.pi * R.C_err_ode) * (etaN N) ^ 7) atTop (nhds 0) := by
          simpa [zero_pow (by norm_num : 7 ≠ 0)] using (tendsto_etaN.pow 7).const_mul (2 * Real.pi * R.C_err_ode)
        have hb : Tendsto (fun N : ℕ => C_X * (muN N) ^ 2) atTop (nhds 0) := by
          simpa [zero_pow (by norm_num : 2 ≠ 0)] using (tendsto_muN.pow 2).const_mul C_X
        simpa using ha.add hb
      exact ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h5 : ∀ᶠ N : ℕ in atTop,
        (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (1 + (muN N) ^ 2) + C_X * muN N ≤ R.b_lo / 3 := by
      have ht : Tendsto (fun N : ℕ =>
          (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (1 + (muN N) ^ 2) + C_X * muN N) atTop (nhds 0) := by
        have ha : Tendsto (fun N : ℕ => (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹ * (1 + (muN N) ^ 2)) atTop (nhds 0) := by
          have h1' : Tendsto (fun N : ℕ => (2 * Real.pi * R.C_err_ode) * (2 * (N : ℝ))⁻¹) atTop (nhds 0) := by
            simpa using ht_ρ.const_mul (2 * Real.pi * R.C_err_ode)
          have h2' : Tendsto (fun N : ℕ => (1 : ℝ) + (muN N) ^ 2) atTop (nhds 1) := by
            simpa [zero_pow (by norm_num : 2 ≠ 0)] using tendsto_const_nhds.add (tendsto_muN.pow 2)
          simpa using h1'.mul h2'
        have hb : Tendsto (fun N : ℕ => C_X * muN N) atTop (nhds 0) := by
          simpa using tendsto_muN.const_mul C_X
        simpa using ha.add hb
      have hblo3 : 0 < R.b_lo / 3 := by linarith [R.hblo_pos]
      exact ht.eventually (Iic_mem_nhds hblo3)
    have h6 : ∀ᶠ N : ℕ in atTop, (2 * R.b_hi) * muN N ≤ 1 / 2 :=
      (by simpa using tendsto_muN.const_mul (2 * R.b_hi) : Tendsto (fun N : ℕ => (2 * R.b_hi) * muN N) atTop (nhds 0)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have h7 : ∀ᶠ N : ℕ in atTop, R.C_err_ode * (muN N) ^ 2 ≤ (R.b_lo / 6) * min (d₀ / 2) 1 := by
      have ht : Tendsto (fun N : ℕ => R.C_err_ode * (muN N) ^ 2) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using (tendsto_muN.pow 2).const_mul R.C_err_ode
      have hpos7 : 0 < (R.b_lo / 6) * min (d₀ / 2) 1 :=
        mul_pos (by linarith [R.hblo_pos]) (lt_min (by linarith [hd₀_pos]) zero_lt_one)
      exact ht.eventually (Iic_mem_nhds hpos7)
    have h8 : ∀ᶠ N : ℕ in atTop, R.C_F_bd * muN N + R.C_err_ode * (etaN N) ^ 7 ≤ d₀ / 2 := by
      have ht : Tendsto (fun N : ℕ => R.C_F_bd * muN N + R.C_err_ode * (etaN N) ^ 7) atTop (nhds 0) := by
        have ha : Tendsto (fun N : ℕ => R.C_F_bd * muN N) atTop (nhds 0) := by
          simpa using tendsto_muN.const_mul R.C_F_bd
        have hb : Tendsto (fun N : ℕ => R.C_err_ode * (etaN N) ^ 7) atTop (nhds 0) := by
          simpa [zero_pow (by norm_num : 7 ≠ 0)] using (tendsto_etaN.pow 7).const_mul R.C_err_ode
        simpa using ha.add hb
      exact ht.eventually (Iic_mem_nhds (by linarith [hd₀_pos]))
    have h9 : ∀ᶠ N : ℕ in atTop, C_X * muN N ≤ R.b_lo / 12 :=
      (by simpa using tendsto_muN.const_mul C_X : Tendsto (fun N : ℕ => C_X * muN N) atTop (nhds 0)).eventually
        (Iic_mem_nhds (by linarith [R.hblo_pos] : 0 < R.b_lo / 12))
    have h10 : ∀ᶠ N in atTop, R.C_Ω * (muN N + (etaN N) ^ 2) * (u_s + 1) ≤ l_s / 2 := by
      have ht : Tendsto (fun N => R.C_Ω * (muN N + (etaN N) ^ 2) * (u_s + 1)) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using
          (((tendsto_muN.add (tendsto_etaN.pow 2)).const_mul R.C_Ω).mul_const (u_s + 1))
      exact ht.eventually (Iic_mem_nhds (by positivity))
    have h11 : ∀ᶠ N : ℕ in atTop, R.C_Δ * etaN N ≤ min (1 / 8) (d₀ / 16) :=
      (by simpa using tendsto_etaN.const_mul R.C_Δ : Tendsto (fun N : ℕ => R.C_Δ * etaN N) atTop (nhds 0)).eventually
        (Iic_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 8) (by linarith [hd₀_pos] : (0 : ℝ) < d₀ / 16)))
    have h12 : ∀ᶠ N in atTop,
        3 * Real.pi * (R.C_B * muN N + R.C_R * (etaN N) ^ 7) < min (I.δ / 8) (d₀ / 8) := by
      have ht : Tendsto (fun N => 3 * Real.pi * (R.C_B * muN N + R.C_R * (etaN N) ^ 7)) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 7 ≠ 0)] using
          ((tendsto_muN.const_mul R.C_B).add ((tendsto_etaN.pow 7).const_mul R.C_R)).const_mul (3 * Real.pi)
      exact ht.eventually (Iio_mem_nhds (lt_min (by linarith [I.hδ]) (by positivity)))
    have h13 : ∀ᶠ N in atTop, C_48 * (muN N) ^ 2 < d₀ / 8 := by
      have ht : Tendsto (fun N => C_48 * (muN N) ^ 2) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using (tendsto_muN.pow 2).const_mul C_48
      exact ht.eventually (Iio_mem_nhds (by positivity))
    have h14 : ∀ᶠ N in atTop, (R.C_B + R.C_R + 1) * (etaN N) ^ 2 ≤ 1 := by
      have ht : Tendsto (fun N => (R.C_B + R.C_R + 1) * (etaN N) ^ 2) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using (tendsto_etaN.pow 2).const_mul (R.C_B + R.C_R + 1)
      exact ht.eventually (Iic_mem_nhds zero_lt_one)
    have h15 : ∀ᶠ N in atTop, C_fl * ((R.C_B + R.C_R + 1) * (etaN N) ^ 2) ≤ 1 / 4 := by
      have ht : Tendsto (fun N => C_fl * ((R.C_B + R.C_R + 1) * (etaN N) ^ 2)) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using
          ((tendsto_etaN.pow 2).const_mul (R.C_B + R.C_R + 1)).const_mul C_fl
      exact ht.eventually (Iic_mem_nhds (by norm_num))
    have h16 : ∀ᶠ N in atTop, (3 * Real.pi + 1) * (C_48 * (muN N) ^ 2) ≤ 1 / 4 := by
      have ht : Tendsto (fun N => (3 * Real.pi + 1) * (C_48 * (muN N) ^ 2)) atTop (nhds 0) := by
        simpa [zero_pow (by norm_num : 2 ≠ 0)] using
          ((tendsto_muN.pow 2).const_mul C_48).const_mul (3 * Real.pi + 1)
      exact ht.eventually (Iic_mem_nhds (by norm_num))
    have hall := h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (h7.and (h8.and
      (h9.and (h10.and (h11.and (h12.and (h13.and (h14.and (h15.and h16))))))))))))))
    obtain ⟨N_ev, hNev⟩ := Filter.eventually_atTop.mp hall
    refine ⟨max R.N_ret N_ev, le_max_left _ _, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
      hNev N (le_trans (le_max_right _ _) hN)
    have hη7 : (etaN N) ^ 7 ≤ (muN N) ^ 3 := etaN_pow7_le_muN_pow3 hN1
    have hμ_pos : 0 < muN N := muN_pos hN1
    have h7a : R.C_err_ode * (etaN N) ^ 7 ≤ (R.b_lo / 6) * muN N * (d₀ / 2) := by
      have hmin : (R.b_lo / 6) * min (d₀ / 2) 1 ≤ (R.b_lo / 6) * (d₀ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith [R.hblo_pos])
      calc R.C_err_ode * (etaN N) ^ 7 ≤ R.C_err_ode * (muN N) ^ 3 :=
            mul_le_mul_of_nonneg_left hη7 R.hCerr_ode.le
        _ = (R.C_err_ode * (muN N) ^ 2) * muN N := by ring
        _ ≤ ((R.b_lo / 6) * (d₀ / 2)) * muN N := mul_le_mul_of_nonneg_right (a7.trans hmin) hμ_pos.le
        _ = (R.b_lo / 6) * muN N * (d₀ / 2) := by ring
    have h7b : R.C_err_ode * (etaN N) ^ 7 ≤ (R.b_lo / 6) * muN N := by
      have hmin : (R.b_lo / 6) * min (d₀ / 2) 1 ≤ (R.b_lo / 6) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith [R.hblo_pos])
      calc R.C_err_ode * (etaN N) ^ 7 ≤ R.C_err_ode * (muN N) ^ 3 :=
            mul_le_mul_of_nonneg_left hη7 R.hCerr_ode.le
        _ = (R.C_err_ode * (muN N) ^ 2) * muN N := by ring
        _ ≤ (R.b_lo / 6) * muN N := mul_le_mul_of_nonneg_right (by linarith) hμ_pos.le
    exact ⟨a1, a2, a3, a4, a5, a6, h7a, h7b, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩
  obtain ⟨N_band, hNb_ret, hNb_all⟩ := hN_large
  -- Helper: shifted centered `StripMap (-d₀) d₀` for any `N ≥ N_band` and `c ∈ [c₀ - δ₁, c₀ + δ₁]`!
  have hmkM : ∀ (N : ℕ), N_band ≤ N → ∀ c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁),
      ∃ (M : StripMap (-d₀) d₀) (e_ext f_ext : ℝ → ℝ → ℝ),
        let F_aut : ℝ → ℝ → ℝ := fun s c' => (R.s_aut N (2 * Real.pi) s c' - s) / muN N
        let Ω_aut : ℝ → ℝ → ℝ := fun s c' =>
          2 * Real.pi * (2 * (N : ℝ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.s_aut N θ s c' + I.Bφ N (R.s_aut N θ s c') c')
        let U : ℝ → ℝ := fun w => Ω_aut (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ)
        let V : ℝ → ℝ := fun w => F_aut (R.s_star N c + w) c
        M.L = (muN N) ^ 2 ∧
        (M.contrRate : ℝ) ≤ 1 - (R.b_lo / 4) * muN N ∧
        (∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀),
          M.X u w = R.X_ret N (2 * Real.pi * u) (R.s_star N c + w) c / (2 * Real.pi) - 2 * (N : ℝ)) ∧
        (∀ u, ∀ w ∈ Ioo (-2 * d₀) (2 * d₀),
          M.S u w = R.S_ret N (2 * Real.pi * u) (R.s_star N c + w) c - R.s_star N c) ∧
        (∀ u w, M.X u w = u + U w + e_ext u w) ∧
        (∀ u w, M.S u w = w + muN N * V w + f_ext u w) ∧
        ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) ∧
        ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) ∧
        V 0 = 0 ∧
        (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) ∧
        (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀, |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) ∧
        ContDiffOn ℝ ∞ (Function.uncurry e_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) ∧
        ContDiffOn ℝ ∞ (Function.uncurry f_ext) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) ∧
        (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
          |iterPDeriv p q (Function.uncurry e_ext) (u, w)| ≤ C₀ * (muN N) ^ 3 ∧
          |iterPDeriv p q (Function.uncurry f_ext) (u, w)| ≤ C₀ * (muN N) ^ 3) := by
    intro N hN c hc
    obtain ⟨_, _, _, h4, h5, h6, h7a, h7b, h8, h9, _⟩ := hNb_all N hN
    have hd02 : d₀ / 2 = R.δ_s_lim / 4 := by dsimp only [d₀]; ring
    rw [hd02] at h7a h8
    exact band_mk_stripMap I R N (le_trans hNb_ret hN) c hc h4 h5 h6 h7a h7b h8 h9

  let M_fam : ∀ (N : ℕ) (c : ℝ), N_band ≤ N → c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁) → StripMap (-d₀) d₀ :=
    fun N c hN hc => (hmkM N hN c hc).choose
  let α : ℕ → ℝ → ℝ := fun N c =>
    if h : N_band ≤ N ∧ c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁) then
      (stripBaseLift (M_fam N c h.1 h.2)).transNum + 2 * (N : ℝ)
    else 0
  let β : ℕ → ℝ → ℝ := fun N c =>
    (2 * Real.pi * (2 * (N : ℝ)) +
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (R.s_aut N θ (R.s_star N c) c + I.Bφ N (R.s_aut N θ (R.s_star N c) c) c)) / (2 * Real.pi)
  -- `β` bi-Lipschitz on `[c₀ - δ₁, c₀ + δ₁]`!
  have hβ_lip : ∀ N ≥ N_band, ∀ c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁),
      ∀ c' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁),
        (l_s / 2) * |c' - c| ≤ |β N c' - β N c| ∧ |β N c' - β N c| ≤ (u_s + l_s / 2) * |c' - c| := by
    intro N hN c hc c' hc'
    have hN_ret : R.N_ret ≤ N := le_trans hNb_ret hN
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    obtain ⟨_, hΩ_cd, _, _, _, hFΩ_bd, _, hss_prop, _, hss_lip⟩ := R.hret_all N hN_ret
    have h10 := (hNb_all N hN).2.2.2.2.2.2.2.2.2.2.1
    let Ω_aut : ℝ → ℝ → ℝ := fun s c'' =>
      2 * Real.pi * (2 * (N : ℝ)) +
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (R.s_aut N θ s c'' + I.Bφ N (R.s_aut N θ s c'') c'')
    let ΔΩ : ℝ × ℝ → ℝ := fun q => Ω_aut q.1 q.2 - 2 * Real.pi * (2 * (N : ℝ) + q.1)
    have hΔΩ_cd : ContDiffOn ℝ ∞ ΔΩ (U_s' ×ˢ U_c') :=
      hΩ_cd.sub (contDiffOn_const.mul (contDiffOn_const.add contDiffOn_fst))
    have hbox_U' : ∀ s ∈ Icc (I.s₀ - R.δ_s_lim / 2) (I.s₀ + R.δ_s_lim / 2),
        ∀ c'' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁), (s, c'') ∈ U_s' ×ˢ U_c' := fun s hs c'' hc'' =>
      ⟨⟨by linarith [hs.1, R.hδs_le, I.hδ], by linarith [hs.2, R.hδs_le, I.hδ]⟩,
       ⟨by linarith [hc''.1, R.hδ₁_le, I.hδ], by linarith [hc''.2, R.hδ₁_le, I.hδ]⟩⟩
    have hconv_box : Convex ℝ (Icc (I.s₀ - R.δ_s_lim / 2) (I.s₀ + R.δ_s_lim / 2) ×ˢ
        Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁)) := (convex_Icc _ _).prod (convex_Icc _ _)
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hμ_pos : 0 < muN N := muN_pos hN1
    have hη_pos : 0 < etaN N := etaN_pos hN1
    have hCΩ0 := R.hCΩ
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := ΔΩ) (s := Icc (I.s₀ - R.δ_s_lim / 2) (I.s₀ + R.δ_s_lim / 2) ×ˢ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
      (C := R.C_Ω * (muN N + (etaN N) ^ 2))
      (fun q hq => (hΔΩ_cd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        (hbox_U' q.1 hq.1 q.2 hq.2))).differentiableAt (by simp))
      (fun q hq => by
        have h1 := (hFΩ_bd 1 (by omega) q (hbox_U' q.1 hq.1 q.2 hq.2)).2.1
        rwa [norm_iteratedFDeriv_one] at h1)
      hconv_box (x := (R.s_star N c, c)) (y := (R.s_star N c', c'))
      ⟨(hss_prop c hc).1, hc⟩ ⟨(hss_prop c' hc').1, hc'⟩
    have hnorm_diff : ‖(R.s_star N c', c') - (R.s_star N c, c)‖ ≤ (u_s + 1) * |c' - c| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      have hss_u : |R.s_star N c' - R.s_star N c| ≤ u_s * |c' - c| := (hss_lip c hc c' hc').2
      exact max_le (hss_u.trans (by nlinarith [abs_nonneg (c' - c)]))
        (by nlinarith [hu_s_pos, abs_nonneg (c' - c)])
    have hΔ_bd : |ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)| / (2 * Real.pi) ≤ (l_s / 2) * |c' - c| := by
      rw [Real.norm_eq_abs] at hmvt
      have h1 : |ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)| ≤
          R.C_Ω * (muN N + (etaN N) ^ 2) * ((u_s + 1) * |c' - c|) :=
        hmvt.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))
      have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      calc _ ≤ |ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)| := div_le_self (abs_nonneg _) h2pi_ge1
        _ ≤ (R.C_Ω * (muN N + (etaN N) ^ 2) * (u_s + 1)) * |c' - c| := by linarith
        _ ≤ (l_s / 2) * |c' - c| := mul_le_mul_of_nonneg_right h10 (abs_nonneg _)
    have hβ_eq : β N c' - β N c =
        (R.s_star N c' - R.s_star N c) + (ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)) / (2 * Real.pi) := by
      dsimp only [β, ΔΩ, Ω_aut]; field_simp [h2pi_pos.ne']; ring
    rw [hβ_eq]
    have hss_lo : l_s * |c' - c| ≤ |R.s_star N c' - R.s_star N c| := (hss_lip c hc c' hc').1
    have hss_hi : |R.s_star N c' - R.s_star N c| ≤ u_s * |c' - c| := (hss_lip c hc c' hc').2
    have htri1 := abs_add_le (R.s_star N c' - R.s_star N c)
      ((ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)) / (2 * Real.pi))
    have htri2 := abs_sub_abs_le_abs_sub (R.s_star N c' - R.s_star N c)
      (-((ΔΩ (R.s_star N c', c') - ΔΩ (R.s_star N c, c)) / (2 * Real.pi)))
    rw [sub_neg_eq_add, abs_neg] at htri2
    rw [abs_div, abs_of_pos h2pi_pos] at htri1 htri2
    constructor <;> linarith [hss_lo, hss_hi, hΔ_bd, htri1, htri2]
  -- Parameter comparison of `M_fam N c` and `M_fam N c'` (gives BOTH `hα_cont` and `hα_lip`!)
  set C_param : ℝ :=
    (4 / R.b_lo) * (R.C_F_bd * (u_s + 1) * C_48 + R.C_err_ode * (u_s + 1) + (2 + R.C_Ω + R.C_err_ode) * (u_s + 1)) + 1
  set C_T_lip : ℝ := (2 + R.C_Ω) * C_param + (2 + R.C_Ω) * (u_s + 1) * C_48 + R.C_err_ode * (u_s + C_param + 1) + 1
  have hCparam_pos : 0 < C_param := by
    have := R.hblo_pos; have := R.hCF_bd; have := R.hCerr_ode; have := R.hCΩ
    dsimp only [C_param]; positivity
  have hCT_pos : 0 < C_T_lip := by
    have := R.hCΩ; have := R.hCerr_ode
    dsimp only [C_T_lip]; positivity
  have hT_diff : ∀ (N : ℕ) (hN : N_band ≤ N) (c : ℝ) (hc : c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁))
      (c' : ℝ) (hc' : c' ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁)) (y : ℝ),
          |(stripBaseLift (M_fam N c' hN hc')).toFun y - (stripBaseLift (M_fam N c hN hc)).toFun y| ≤
            |β N c' - β N c| + C_T_lip * muN N * |c' - c| := by
    intro N hN c hc c' hc' y
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hμ_pos : 0 < muN N := muN_pos hN1
    have hμ_le_min : muN N ≤ μ_min := (hNb_all N hN).1
    obtain ⟨e₁, f₁, hML₁, _, hMX₁, hMS₁, hX₁, hS₁, hU₁_cd, hV₁_cd, hV₁0, hV₁_d, hUV₁, he₁_cd, hf₁_cd, hef₁⟩ :=
      (hmkM N hN c hc).choose_spec
    obtain ⟨_, _, hML₂, hq₂, hMX₂, hMS₂, _⟩ := (hmkM N hN c' hc').choose_spec
    have hc48_1 := hcenter_all (muN N) hμ_pos hμ_le_min (M_fam N c hN hc) hML₁ _ _ e₁ f₁ hX₁ hS₁ hU₁_cd hV₁_cd
      hV₁0 hV₁_d hUV₁ he₁_cd hf₁_cd hef₁
    have hw1_bd : ∀ u, |(M_fam N c hN hc).fixedGraph.1 u| ≤ C_48 * (muN N) ^ 2 := fun u => by
      simpa [iteratedDeriv_zero] using hc48_1.2.1 0 (by omega) u
    exact band_T_diff I R C_48 hC48_pos N (le_trans hNb_ret hN) c hc c' hc'
      (M_fam N c hN hc) (M_fam N c' hN hc') hML₁ hML₂ hq₂ hMX₁ hMS₁ hMX₂ hMS₂ hw1_bd y

  -- Deduce `hα_cont`, `hαβ`, `hα_lip`, and `dioph_data`!
  set C_lip_out : ℝ := 4 * C_lin + 4 * C_T_lip / l_s + 8 * C_lin * C_T_lip / l_s + 1
  have hClip_nn : 0 ≤ C_lip_out := by dsimp only [C_lip_out]; positivity
  refine ⟨⟨R.δ₁, R.hδ₁_pos, R.hδ₁_le, N_band, le_trans R.hN_ret hNb_ret,
    l_s / 2, u_s + l_s / 2, C_g0, C_lip_out, by positivity, by positivity, hCg0_pos.le, hClip_nn,
    α, β, ?_, hβ_lip, ?_, ?_, ?_⟩⟩
  · -- (1) `hα_cont` via `ParameterTuning.continuousOn_transNum_of_unif`!
    intro N hN
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hμ1 : muN N ≤ 1 := (muN_le_etaN hN1).trans (etaN_le_one hN1)
    let T_fam : ℝ → CircleLift := fun c =>
      if hc : c ∈ Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁) then stripBaseLift (M_fam N c hN hc)
      else ⟨id, continuous_id, monotone_id, fun _ => rfl⟩
    have hcont_shift : ContinuousOn (fun c => (T_fam c).transNum) (Icc (I.c₀ - R.δ₁) (I.c₀ + R.δ₁)) :=
      continuousOn_transNum_of_unif (K := u_s + l_s / 2 + C_T_lip) (by positivity) T_fam
        (fun c hc c' hc' y => by
          simp only [T_fam, hc, hc', ↓reduceDIte]
          have h1 := hT_diff N hN c hc c' hc' y
          have h2 := (hβ_lip N hN c hc c' hc').2
          have h3 : C_T_lip * muN N * |c' - c| ≤ C_T_lip * |c' - c| :=
            mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCT_pos.le hμ1) (abs_nonneg _)
          linarith)
    refine (hcont_shift.add (continuousOn_const (c := 2 * (N : ℝ)))).congr fun c hc => ?_
    simp only [α, T_fam, hN, hc, and_self, ↓reduceDIte, Pi.add_apply]
  · -- (2) `hαβ`: `|α N c - β N c| ≤ C_g0 * N^{-2}`!
    intro N hN c hc
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hμ_pos : 0 < muN N := muN_pos hN1
    have hμ_le_min : muN N ≤ μ_min := (hNb_all N hN).1
    obtain ⟨e₁, f₁, hML₁, _, _, _, hX₁, hS₁, hU₁_cd, hV₁_cd, hV₁0, hV₁_d, hUV₁, he₁_cd, hf₁_cd, hef₁⟩ :=
      (hmkM N hN c hc).choose_spec
    have hcent := hcenter_all (muN N) hμ_pos hμ_le_min (M_fam N c hN hc) hML₁ _ _ e₁ f₁ hX₁ hS₁
      hU₁_cd hV₁_cd hV₁0 hV₁_d hUV₁ he₁_cd hf₁_cd hef₁
    have hα_eq : α N c - β N c =
        (stripBaseLift (M_fam N c hN hc)).transNum -
          ((2 * Real.pi * (2 * (N : ℝ)) +
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              (R.s_aut N θ (R.s_star N c + 0) c + I.Bφ N (R.s_aut N θ (R.s_star N c + 0) c) c)) /
            (2 * Real.pi) - 2 * (N : ℝ)) := by
      simp only [α, β, hN, hc, and_self, ↓reduceDIte, add_zero]; ring
    rw [hα_eq]
    exact hcent.2.2.1.trans (mul_le_mul_of_nonneg_left (muN_sq_le_N_rpow_neg2 hN1) hCg0_pos.le)
  · -- (3) `hα_lip` via `ParameterTuning.transNum_sharp_lip_at_dioph`!
    intro N hN c hc hdioph c' hc'
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hμ_pos : 0 < muN N := muN_pos hN1
    have hμ_le_min : muN N ≤ μ_min := (hNb_all N hN).1
    have hM_ge : M_min ≤ (N : ℝ) ^ 2 := (hNb_all N hN).2.1
    have hε_le_half : C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ) ≤ 1 / 2 := (hNb_all N hN).2.2.1
    obtain ⟨e₁, f₁, hML₁, _, _, _, hX₁, hS₁, hU₁_cd, hV₁_cd, hV₁0, hV₁_d, hUV₁, he₁_cd, hf₁_cd, hef₁⟩ :=
      (hmkM N hN c hc).choose_spec
    have hdioph_sh : IsDioph1D ((N : ℝ) ^ 2) (stripBaseLift (M_fam N c hN hc)).transNum := by
      have h1 : (stripBaseLift (M_fam N c hN hc)).transNum = α N c - ((2 * (N : ℤ) : ℤ) : ℝ) := by
        simp only [α, hN, hc, and_self, ↓reduceDIte]; push_cast; ring
      rw [h1]
      exact isDioph1D_sub_int (2 * (N : ℤ)) hdioph
    have hcent := (hcenter_all (muN N) hμ_pos hμ_le_min (M_fam N c hN hc) hML₁ _ _ e₁ f₁ hX₁ hS₁
      hU₁_cd hV₁_cd hV₁0 hV₁_d hUV₁ he₁_cd hf₁_cd hef₁).2.2.2 hM_ge (muN_le_Nsq_rpow_neg11 hN1) hdioph_sh
    obtain ⟨_, H, _, hH_cd, _, hH_mono, _, _, hH_per, hH_conj, _, hH_deriv⟩ := hcent
    set D : ℝ := (1 + (2 * C_T_lip / l_s) * muN N) * |β N c' - β N c|
    have hT_le_D : ∀ y, |(stripBaseLift (M_fam N c' hN hc')).toFun y - (stripBaseLift (M_fam N c hN hc)).toFun y| ≤ D := by
      intro y
      have h1 := hT_diff N hN c hc c' hc' y
      have h2 := (hβ_lip N hN c hc c' hc').1
      have hc_le : |c' - c| ≤ (2 / l_s) * |β N c' - β N c| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl_s_pos]; linarith
      calc _ ≤ |β N c' - β N c| + C_T_lip * muN N * ((2 / l_s) * |β N c' - β N c|) :=
            h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc_le (mul_nonneg hCT_pos.le hμ_pos.le)))
        _ = D := by dsimp only [D]; ring
    have hsh := transNum_sharp_lip_at_dioph (stripBaseLift (M_fam N c hN hc)) (stripBaseLift (M_fam N c' hN hc'))
      (ε := C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ)) (D := D)
      (by positivity) hε_le_half (by dsimp only [D]; positivity)
      (hH_cd.of_le (by simp)) hH_mono hH_per (fun u => hH_conj u) hH_deriv hT_le_D
    have hα_sub : α N c' - α N c =
        (stripBaseLift (M_fam N c' hN hc')).transNum - (stripBaseLift (M_fam N c hN hc)).transNum := by
      simp only [α, hN, hc, hc', and_self, ↓reduceDIte]; ring
    rw [hα_sub]
    have hN30_le : ((N : ℝ) ^ 2) ^ (-15 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hμ_le_N2 : muN N ≤ (N : ℝ) ^ (-2 : ℝ) := by
      have h1 := muN_sq_le_N_rpow_neg2 hN1
      unfold muN
      have h2 : (2 * (N : ℝ))⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hN_pos (by linarith)
      have h3 : ((2 * (N : ℝ))⁻¹) ^ 30 ≤ ((N : ℝ)⁻¹) ^ 30 := pow_le_pow_left₀ (by positivity) h2 30
      have h4 : ((N : ℝ)⁻¹) ^ 30 ≤ ((N : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hN_ge1) (by omega)
      have h5 : ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_two, inv_pow]
      linarith
    have hN2_le1 : (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hN_pos.le, Real.rpow_two]; exact inv_le_one_of_one_le₀ (by nlinarith)
    have hprod_le : (1 + 2 * (C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ))) * (1 + (2 * C_T_lip / l_s) * muN N) ≤
        1 + C_lip_out * (N : ℝ) ^ (-2 : ℝ) := by
      have h1 : 1 + 2 * (C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ)) ≤ 1 + 2 * C_lin * (N : ℝ) ^ (-2 : ℝ) := by
        nlinarith [hN30_le, hClin_pos]
      have h2 : 1 + (2 * C_T_lip / l_s) * muN N ≤ 1 + (2 * C_T_lip / l_s) * (N : ℝ) ^ (-2 : ℝ) := by
        have hnn : 0 ≤ 2 * C_T_lip / l_s := by positivity
        nlinarith [hμ_le_N2, hnn]
      have h3 : (1 + 2 * C_lin * (N : ℝ) ^ (-2 : ℝ)) * (1 + (2 * C_T_lip / l_s) * (N : ℝ) ^ (-2 : ℝ)) ≤
          1 + C_lip_out * (N : ℝ) ^ (-2 : ℝ) := by
        have hN2_sq : ((N : ℝ) ^ (-2 : ℝ)) ^ 2 ≤ (N : ℝ) ^ (-2 : ℝ) := by
          have hnn : 0 ≤ (N : ℝ) ^ (-2 : ℝ) := by positivity
          nlinarith [hN2_le1, hnn]
        have hnn_p : 0 ≤ 4 * C_lin * C_T_lip / l_s := by positivity
        have hN2_nn : 0 ≤ (N : ℝ) ^ (-2 : ℝ) := by positivity
        have hexp : (1 + 2 * C_lin * (N : ℝ) ^ (-2 : ℝ)) * (1 + (2 * C_T_lip / l_s) * (N : ℝ) ^ (-2 : ℝ)) =
            1 + (2 * C_lin + 2 * C_T_lip / l_s) * (N : ℝ) ^ (-2 : ℝ) +
              (4 * C_lin * C_T_lip / l_s) * ((N : ℝ) ^ (-2 : ℝ)) ^ 2 := by ring
        have hquad : (4 * C_lin * C_T_lip / l_s) * ((N : ℝ) ^ (-2 : ℝ)) ^ 2 ≤
            (4 * C_lin * C_T_lip / l_s) * (N : ℝ) ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left hN2_sq hnn_p
        have hcoef : (2 * C_lin + 2 * C_T_lip / l_s) + 4 * C_lin * C_T_lip / l_s ≤ C_lip_out := by
          dsimp only [C_lip_out]
          have h1' : 0 ≤ C_T_lip / l_s := by positivity
          have heq1 : 2 * C_T_lip / l_s = 2 * (C_T_lip / l_s) := by ring
          have heq2 : 4 * C_T_lip / l_s = 4 * (C_T_lip / l_s) := by ring
          have heq3 : 8 * C_lin * C_T_lip / l_s = 2 * (4 * C_lin * C_T_lip / l_s) := by ring
          linarith only [hClin_pos, h1', hnn_p, heq1, heq2, heq3]
        have hmul := mul_le_mul_of_nonneg_right hcoef hN2_nn
        linarith only [hexp, hquad, hmul]
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans h3
    calc _ ≤ (1 + 2 * (C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ))) * D := hsh
      _ = ((1 + 2 * (C_lin * ((N : ℝ) ^ 2) ^ (-15 : ℝ))) * (1 + (2 * C_T_lip / l_s) * muN N)) * |β N c' - β N c| := by
          dsimp only [D]; ring
      _ ≤ (1 + C_lip_out * (N : ℝ) ^ (-2 : ℝ)) * |β N c' - β N c| :=
          mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
  · -- (4) `dioph_data`: delegate to `band_dioph_data`!
    intro N hN c hc hdioph
    have hN_ret : R.N_ret ≤ N := le_trans hNb_ret hN
    have hN1 : 1 ≤ N := by have := R.hN_ret; omega
    have hμ_pos : 0 < muN N := muN_pos hN1
    obtain ⟨hμ_le_min, hM_ge, _, _, _, _, _, _, _, _, _, h11, h12, h13, h14, h15, h16⟩ := hNb_all N hN
    set M := M_fam N c hN hc
    obtain ⟨e₁, f₁, hML, _, hMX, hMS, hX₁, hS₁, hU₁_cd, hV₁_cd, hV₁0, hV₁_d, hUV₁, he₁_cd, hf₁_cd, hef₁⟩ :=
      (hmkM N hN c hc).choose_spec
    have hdioph_sh : IsDioph1D ((N : ℝ) ^ 2) (stripBaseLift M).transNum := by
      have h1 : (stripBaseLift M).transNum = α N c - ((2 * (N : ℤ) : ℤ) : ℝ) := by
        simp only [α, hN, hc, and_self, ↓reduceDIte]; push_cast; ring
      rw [h1]
      exact isDioph1D_sub_int (2 * (N : ℤ)) hdioph
    have hcent := hcenter_all (muN N) hμ_pos hμ_le_min M hML _ _ e₁ f₁ hX₁ hS₁ hU₁_cd hV₁_cd
      hV₁0 hV₁_d hUV₁ he₁_cd hf₁_cd hef₁
    obtain ⟨hfix_smooth, H, _, hH_cd, _, _, _, _, hH_per, hH_conj, hH_pos, _⟩ :=
      hcent.2.2.2 hM_ge (muN_le_Nsq_rpow_neg11 hN1) hdioph_sh
    have hα_eq : α N c = (stripBaseLift M).transNum + 2 * (N : ℝ) := by
      dsimp only [M]; simp only [α, hN, hc, and_self, ↓reduceDIte]
    exact band_dioph_data I R C_48 C_fl hC48_pos hCfl_pos hflow_fd N hN_ret c hc M
      hMX hMS hcent.2.1 hfix_smooth H hH_cd hH_per hH_conj hH_pos (α N c) hα_eq
      h11 h12 h13 h14 h15 h16

end AttractingTori.Proofs.BandAssembly
