-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.ODEFlows
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.FlowTransfer

open scoped ContDiff Topology RealInnerProductSpace
open Set Metric Filter AttractingTori AttractingTori.Proofs.ODEFlows

/-!
# Flow Transfer: `quotNorm`, `EmbeddedTorus` geometry, time-reparametrization, and diffeomorphism pullback

This file provides the transfer lemmas used across Sections 5a, 5b, and 6b:
1. `EmbeddedTorus.isCompact_carrier`, `EmbeddedTorus.tangentSpace_param`, `deriv_mem_tangentAt_of_mem_carrier`.
2. `quotNorm` algebra: nonnegativity, invariance under adding elements of `W`, operator-norm bound
   `quotNorm W₂ (L v) ≤ ‖L‖ * quotNorm W₁ v`.
3. Positive `C^∞` time-reparametrization `V' = m • V` (`m > 0` on compact `K`):
   preserves `IsInvariantSet`, `IsLocallyMaximal`, and `∀ j ≥ 1, IsAbsJNormallyAttracting`.
4. `C^∞` diffeomorphism transfer (including `ℝ³ ≃ S³ \ {N}` for stereographic projection and
   `ℝ^{d+1} × S¹` polar coordinates for `HigherDimLift`): preserves `EmbeddedTorus`, `IsInvariantSet`,
   `IsLocallyMaximal`, `SmoothlyConjToDiophantineFlow`, `IsAbsJNormallyAttracting`, and Hausdorff convergence.
-/

/-! ### 1. `EmbeddedTorus` compactness, tangent spaces, and `quotNorm` lemmas -/

/-- Every embedded torus has compact carrier (image of the unit cube `[0, 1]^d`). -/
theorem _root_.AttractingTori.EmbeddedTorus.isCompact_carrier {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) : IsCompact T.carrier := by
  let cube : Set (Euc d) := (EuclideanSpace.equiv (Fin d) ℝ).symm '' Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hcube_comp : IsCompact cube :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hcont : Continuous T.param := T.smooth.continuous
  have heq : T.carrier = T.param '' cube := by
    ext y
    constructor
    · rintro ⟨θ, rfl⟩
      let k : Fin d → ℤ := fun i => ⌊θ.ofLp i⌋
      let θ' : Euc d := θ - WithLp.toLp 2 (fun i => (k i : ℝ))
      refine ⟨θ', ?_, ?_⟩
      · refine ⟨fun i => θ'.ofLp i, fun i _ => ?_, by ext i; rfl⟩
        change θ.ofLp i - (⌊θ.ofLp i⌋ : ℝ) ∈ Icc 0 1
        exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one (θ.ofLp i)])⟩
      · have h1 : θ = θ' + WithLp.toLp 2 (fun i => (k i : ℝ)) := by simp [θ']
        conv_rhs => rw [h1]
        exact (T.periodic θ' k).symm
    · rintro ⟨θ, _, rfl⟩
      exact ⟨θ, rfl⟩
  rw [heq]
  exact hcube_comp.image hcont

/-- The tangent space `T.tangentAt θ` is independent of the choice of lift `θ` of `p ∈ T.carrier`. -/
lemma _root_.AttractingTori.EmbeddedTorus.tangentAt_eq_of_param_eq {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) {θ₁ θ₂ : Euc d} (h : T.param θ₁ = T.param θ₂) :
    T.tangentAt θ₁ = T.tangentAt θ₂ := by
  obtain ⟨k, hk⟩ := T.injModZ θ₁ θ₂ h
  let shift : Euc d := WithLp.toLp 2 (fun i => (k i : ℝ))
  have hθ : θ₁ = θ₂ + shift := by
    ext i
    have hi := hk i
    simp only [shift, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
    linarith
  have hfun : (fun x => T.param (x + shift)) = T.param := funext fun x => T.periodic x k
  have hfd : fderiv ℝ T.param θ₁ = fderiv ℝ T.param θ₂ := by
    rw [hθ]
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := T.param) (x := θ₂) shift
    rw [hfun] at hcomp
    exact hcomp.symm
  simp only [EmbeddedTorus.tangentAt, hfd]

/-- At `p = T.param θ`, `T.tangentSpace (T.param θ) = T.tangentAt θ`. -/
lemma _root_.AttractingTori.EmbeddedTorus.tangentSpace_param {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) (θ : Euc d) :
    T.tangentSpace (T.param θ) = T.tangentAt θ := by
  unfold EmbeddedTorus.tangentSpace
  have hmem : T.param θ ∈ T.carrier := ⟨θ, rfl⟩
  rw [dif_pos hmem]
  exact T.tangentAt_eq_of_param_eq (Classical.choose_spec hmem)

/-- `quotNorm W v` is nonnegative. -/
lemma quotNorm_nonneg {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) :
    0 ≤ quotNorm W v := by
  unfold quotNorm
  exact Real.sInf_nonneg fun x ⟨w, _, hw⟩ => hw ▸ norm_nonneg _

lemma quotNorm_bddBelow {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) :
    BddBelow ((fun w => ‖v - w‖) '' (W : Set (Euc n))) :=
  ⟨0, fun _ ⟨_, _, hx⟩ => hx ▸ norm_nonneg _⟩

lemma quotNorm_nonempty {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) :
    ((fun w => ‖v - w‖) '' (W : Set (Euc n))).Nonempty :=
  ⟨‖v - 0‖, 0, W.zero_mem, rfl⟩

/-- `quotNorm W v ≤ ‖v - w‖` for every `w ∈ W`. -/
lemma quotNorm_le_norm_sub {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) {w : Euc n} (hw : w ∈ W) :
    quotNorm W v ≤ ‖v - w‖ :=
  csInf_le (quotNorm_bddBelow W v) ⟨w, hw, rfl⟩

/-- `quotNorm W v ≤ ‖v‖`. -/
lemma quotNorm_le_norm {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) :
    quotNorm W v ≤ ‖v‖ := by
  simpa using quotNorm_le_norm_sub W v W.zero_mem

/-- Adding a vector in `W` does not change `quotNorm W v`. -/
lemma quotNorm_add_mem {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) {w : Euc n} (hw : w ∈ W) :
    quotNorm W (v + w) = quotNorm W v := by
  unfold quotNorm
  congr 1
  ext r
  simp only [mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u - w, W.sub_mem hu hw, ?_⟩
    congr 1; abel
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u + w, W.add_mem hu hw, ?_⟩
    congr 1; abel

/-- Adding a scalar multiple of a vector in `W` does not change `quotNorm W v`. -/
lemma quotNorm_add_smul_mem {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) (c : ℝ) {w : Euc n}
    (hw : w ∈ W) :
    quotNorm W (v + c • w) = quotNorm W v :=
  quotNorm_add_mem W v (W.smul_mem c hw)

/-- `quotNorm W v = 0` whenever `v ∈ W`. -/
lemma quotNorm_eq_zero_of_mem {n : ℕ} (W : Submodule ℝ (Euc n)) {v : Euc n} (hv : v ∈ W) :
    quotNorm W v = 0 :=
  le_antisymm (by simpa using quotNorm_le_norm_sub W v hv) (quotNorm_nonneg W v)

/-- Bounded linear map sending `W₁` into `W₂` satisfies `quotNorm W₂ (L v) ≤ ‖L‖ * quotNorm W₁ v`. -/
lemma quotNorm_map_le {n m : ℕ} {W₁ : Submodule ℝ (Euc n)} {W₂ : Submodule ℝ (Euc m)}
    (L : Euc n →L[ℝ] Euc m) (hW : ∀ w ∈ W₁, L w ∈ W₂) (v : Euc n) :
    quotNorm W₂ (L v) ≤ ‖L‖ * quotNorm W₁ v := by
  by_cases hL : ‖L‖ = 0
  · have hL0 : L = 0 := norm_eq_zero.mp hL
    rw [hL, zero_mul, hL0]
    change quotNorm W₂ 0 ≤ 0
    rw [quotNorm_eq_zero_of_mem W₂ W₂.zero_mem]
  · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL)
    rw [← div_le_iff₀' hLpos]
    refine le_csInf (quotNorm_nonempty W₁ v) ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [div_le_iff₀' hLpos]
    calc quotNorm W₂ (L v) ≤ ‖L v - L w‖ := quotNorm_le_norm_sub W₂ (L v) (hW w hw)
      _ = ‖L (v - w)‖ := by rw [map_sub]
      _ ≤ ‖L‖ * ‖v - w‖ := ContinuousLinearMap.le_opNorm L (v - w)

/-- If a curve `γ : ℝ → Euc n` stays in `T.carrier` (`r ≥ 1`), passes through `T.param θ` at `0`,
and has derivative `v` at `0`, then `v ∈ T.tangentAt θ`. -/
lemma deriv_mem_tangentAt_of_mem_carrier {r : WithTop ℕ∞} (hr : 1 ≤ r) {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) {θ : Euc d} {γ : ℝ → Euc n} {v : Euc n}
    (hγ0 : γ 0 = T.param θ) (hγ_mem : ∀ t : ℝ, γ t ∈ T.carrier) (hderiv : HasDerivAt γ v 0) :
    v ∈ T.tangentAt θ := by
  -- Step 1: By compactness of θ + [-1/2, 1/2]^d and T.injModZ, if T.param θ_k → T.param θ
  -- with θ_k ∈ θ + [-1/2, 1/2]^d, then θ_k → θ!
  let box : Set (Euc d) :=
    (fun z => θ + z) '' ((EuclideanSpace.equiv (Fin d) ℝ).symm ''
      Set.pi Set.univ (fun _ => Icc (-(1 / 2 : ℝ)) (1 / 2)))
  have hbox_comp : IsCompact box :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).image
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).image (continuous_const.add continuous_id)
  have hlift : ∀ p ∈ T.carrier, ∃ η ∈ box, T.param η = p := by
    rintro p ⟨θ₀, rfl⟩
    let k : Fin d → ℤ := fun i => round (θ₀.ofLp i - θ.ofLp i)
    let η : Euc d := θ₀ - WithLp.toLp 2 (fun i => (k i : ℝ))
    refine ⟨η, ?_, ?_⟩
    · refine ⟨η - θ, ?_, by abel⟩
      refine ⟨fun i => (η - θ).ofLp i, fun i _ => ?_, by ext i; rfl⟩
      change (θ₀.ofLp i - (k i : ℝ)) - θ.ofLp i ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      have h1 := abs_sub_round (θ₀.ofLp i - θ.ofLp i)
      rw [abs_le] at h1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h1 : θ₀ = η + WithLp.toLp 2 (fun i => (k i : ℝ)) := by simp [η]
      conv_rhs => rw [h1]
      exact (T.periodic η k).symm
  -- Note: on box, if T.param η = T.param θ then for each i, |η_i - θ_i| ≤ 1/2 and η_i - θ_i ∈ ℤ, so η = θ!
  have huniq : ∀ η ∈ box, T.param η = T.param θ → η = θ := by
    intro η hη heq
    obtain ⟨k, hk⟩ := T.injModZ η θ heq
    rcases hη with ⟨z, ⟨f, hf, rfl⟩, rfl⟩
    ext i
    have hki : (k i : ℝ) = f i := by
      have hi := hk i
      simpa using hi.symm
    have hmem := hf i (mem_univ i)
    rw [← hki] at hmem
    have hk0 : k i = 0 := by
      have h1 : (-1 : ℝ) < (k i : ℝ) := by linarith [hmem.1]
      have h2 : (k i : ℝ) < 1 := by linarith [hmem.2]
      have h1' : (-1 : ℤ) < k i := by exact_mod_cast h1
      have h2' : k i < (1 : ℤ) := by exact_mod_cast h2
      omega
    have hf0 : f i = 0 := by rw [← hki, hk0]; simp
    simp [hf0]
  -- Pick sequence t_m = 1 / (m + 1) and lifts η_m ∈ box with T.param η_m = γ (t_m)
  let tm : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have htm_pos : ∀ m, 0 < tm m := fun m => by dsimp only [tm]; positivity
  have htm_zero : Tendsto tm atTop (nhds 0) := by
    simpa [tm] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hex_η : ∀ m, ∃ η ∈ box, T.param η = γ (tm m) := fun m => hlift _ (hγ_mem (tm m))
  choose η hη_box hη_eq using hex_η
  -- Show η m → θ using compactness of box
  have hη_tend : Tendsto η atTop (nhds θ) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    rcases hnot with ⟨ε, hε, hfreq⟩
    have hex_sub : ∀ k : ℕ, ∃ m ≥ k, ε ≤ dist (η m) θ := hfreq
    choose g hg_ge hg_dist using hex_sub
    -- Build strictly increasing subsequence
    let φ : ℕ → ℕ := Nat.rec (g 0) (fun _ prev => g (prev + 1))
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hg_ge (φ k + 1))
    have hφ_dist : ∀ k, ε ≤ dist (η (φ k)) θ := fun k => by
      cases k with
      | zero => exact hg_dist 0
      | succ k => exact hg_dist (φ k + 1)
    obtain ⟨η₀, hη₀_box, ψ, hψ_strict, hψ_tend⟩ := hbox_comp.tendsto_subseq (fun k => hη_box (φ k))
    have hparam_tend : Tendsto (fun k => T.param (η (φ (ψ k)))) atTop (nhds (T.param η₀)) :=
      (T.smooth.continuous.continuousAt).tendsto.comp hψ_tend
    have hγ_tend : Tendsto (fun k => γ (tm (φ (ψ k)))) atTop (nhds (T.param θ)) := by
      rw [← hγ0]
      exact hderiv.continuousAt.tendsto.comp (htm_zero.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
    have hparam_eq : (fun k => T.param (η (φ (ψ k)))) = (fun k => γ (tm (φ (ψ k)))) :=
      funext fun k => hη_eq _
    rw [hparam_eq] at hparam_tend
    have hη₀_eq : η₀ = θ := huniq η₀ hη₀_box (tendsto_nhds_unique hparam_tend hγ_tend)
    rw [hη₀_eq] at hψ_tend
    have hdist0 : Tendsto (fun k => dist (η (φ (ψ k))) θ) atTop (nhds 0) := by
      simpa [dist_self] using hψ_tend.dist (tendsto_const_nhds (x := θ))
    have hge : ε ≤ 0 := ge_of_tendsto hdist0 (Filter.Eventually.of_forall fun k => hφ_dist (ψ k))
    linarith
  -- Step 2: fderiv ℝ T.param θ is injective on finite-dimensional Euc d, hence bounded below by c > 0!
  set L : Euc d →L[ℝ] Euc n := fderiv ℝ T.param θ
  have hL_inj : Function.Injective L := T.immersion θ
  have hL_lower : ∃ c > (0 : ℝ), ∀ w : Euc d, c * ‖w‖ ≤ ‖L w‖ := by
    by_cases hd0 : d = 0
    · refine ⟨1, zero_lt_one, fun w => ?_⟩
      have hw0 : w = 0 := by ext i; exact (Fin.elim0 (hd0 ▸ i))
      simp [hw0]
    · have hsphere_comp : IsCompact (Metric.sphere (0 : Euc d) 1) := isCompact_sphere 0 1
      have hsphere_ne : (Metric.sphere (0 : Euc d) 1).Nonempty := by
        let e₀ : Euc d := WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then (1 : ℝ) else 0)
        refine ⟨e₀, ?_⟩
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin d, (e₀.ofLp i) ^ 2 = 1 := by
          have h0 : (⟨0, Nat.pos_of_ne_zero hd0⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
          rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hd0⟩]
          · simp [e₀]
          · intro b _ hb
            have hne : b.val ≠ 0 := fun h => hb (Fin.ext h)
            simp [e₀, hne]
          · intro h; exact (h h0).elim
        simp [Real.norm_eq_abs, hsum]
      obtain ⟨w₀, hw₀, hmin⟩ := hsphere_comp.exists_isMinOn hsphere_ne L.continuous.norm.continuousOn
      have hc_pos : 0 < ‖L w₀‖ := by
        rw [norm_pos_iff]
        intro h0
        have hw0 : w₀ = 0 := hL_inj (by rwa [map_zero])
        have hnorm1 : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
        rw [hw0, norm_zero] at hnorm1
        norm_num at hnorm1
      refine ⟨‖L w₀‖, hc_pos, fun w => ?_⟩
      by_cases hw : w = 0
      · simp [hw]
      · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have hmem : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : Euc d) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hwn)]
        have h1 : ‖L w₀‖ ≤ ‖L (‖w‖⁻¹ • w)‖ := hmin hmem
        rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ hwn] at h1
        exact h1
  obtain ⟨c, hc_pos, hL_ge⟩ := hL_lower
  -- Step 3: Differentiability of T.param at θ gives ‖T.param (η m) - T.param θ - L (η m - θ)‖ ≤ (c/2) ‖η m - θ‖ eventually!
  have hT_diff : HasFDerivAt T.param L θ :=
    (T.smooth.of_le hr).differentiable one_ne_zero θ |>.hasFDerivAt
  have hrem := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hT_diff) (by linarith : 0 < c / 2))
  have hev_rem : ∀ᶠ m in atTop, ‖T.param (η m) - T.param θ - L (η m - θ)‖ ≤ (c / 2) * ‖η m - θ‖ :=
    hη_tend.eventually hrem
  -- Also (γ (tm m) - γ 0) / tm m → v, so bounded!
  have hslope_tend : Tendsto (fun m => (tm m)⁻¹ • (γ (tm m) - γ 0)) atTop (nhds v) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hderiv
    have h2 : Tendsto tm atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htm_zero
        (Filter.Eventually.of_forall fun m => ne_of_gt (htm_pos m))
    simpa [Function.comp_def, slope_def_module, sub_zero] using h1.comp h2
  have hslope_bd : ∃ B : ℝ, ∀ᶠ m in atTop, ‖(tm m)⁻¹ • (γ (tm m) - γ 0)‖ ≤ B := by
    refine ⟨‖v‖ + 1, ?_⟩
    filter_upwards [hslope_tend.norm.eventually (gt_mem_nhds (by linarith : ‖v‖ < ‖v‖ + 1))] with m hm
    exact hm.le
  obtain ⟨B, hB_ev⟩ := hslope_bd
  -- Therefore w_m := (tm m)⁻¹ • (η m - θ) is bounded in Euc d!
  let wm : ℕ → Euc d := fun m => (tm m)⁻¹ • (η m - θ)
  have hwm_bd : ∀ᶠ m in atTop, ‖wm m‖ ≤ (2 / c) * B := by
    filter_upwards [hev_rem, hB_ev] with m hrm hBm
    have h1 : (c / 2) * ‖η m - θ‖ ≤ ‖T.param (η m) - T.param θ‖ := by
      have htri := norm_sub_norm_le (L (η m - θ)) (T.param (η m) - T.param θ)
      have hsym : ‖L (η m - θ) - (T.param (η m) - T.param θ)‖ =
          ‖T.param (η m) - T.param θ - L (η m - θ)‖ := norm_sub_rev _ _
      rw [hsym] at htri
      linarith [hL_ge (η m - θ)]
    have h2 : ‖wm m‖ = (tm m)⁻¹ * ‖η m - θ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htm_pos m))]
    have h3 : ‖(tm m)⁻¹ • (γ (tm m) - γ 0)‖ = (tm m)⁻¹ * ‖T.param (η m) - T.param θ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htm_pos m)), hη_eq m, hγ0]
    rw [h3] at hBm
    rw [h2]
    have h4 : (c / 2) * ((tm m)⁻¹ * ‖η m - θ‖) ≤ (tm m)⁻¹ * ‖T.param (η m) - T.param θ‖ := by
      have := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (htm_pos m)).le
      linarith
    have h5 : (c / 2) * ((tm m)⁻¹ * ‖η m - θ‖) ≤ B := h4.trans hBm
    calc (tm m)⁻¹ * ‖η m - θ‖ = (2 / c) * ((c / 2) * ((tm m)⁻¹ * ‖η m - θ‖)) := by field_simp
      _ ≤ (2 / c) * B := mul_le_mul_of_nonneg_left h5 (by positivity)
  -- Extract convergent subsequence wm (ψ k) → w₀ using compactness of closedBall 0 R in Euc d!
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hwm_bd
  let R : ℝ := max ((2 / c) * B) 0
  have hcomp_ball : IsCompact (closedBall (0 : Euc d) R) := isCompact_closedBall 0 R
  obtain ⟨w₀, _, ψ, hψ_strict, hψ_tend⟩ := hcomp_ball.tendsto_subseq
    (fun k => mem_closedBall_zero_iff.mpr ((hN₀ (k + N₀) (Nat.le_add_left N₀ k)).trans (le_max_left _ _)))
  -- Along the subsequence, (tm (ψ k + N₀))⁻¹ • (γ (tm (ψ k + N₀)) - γ 0) → L w₀ AND → v!
  have hLw₀_tend : Tendsto (fun k => L (wm (ψ k + N₀))) atTop (nhds (L w₀)) :=
    L.continuous.continuousAt.tendsto.comp hψ_tend
  have herr_tend : Tendsto (fun k => (tm (ψ k + N₀))⁻¹ • (γ (tm (ψ k + N₀)) - γ 0) - L (wm (ψ k + N₀)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    have hR1 : 0 < R + 1 := by positivity
    have hrem_ε := (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hT_diff)
      (by positivity : 0 < ε / (R + 1)))
    have hev : ∀ᶠ k in atTop, ‖T.param (η (ψ k + N₀)) - T.param θ - L (η (ψ k + N₀) - θ)‖ ≤
        (ε / (R + 1)) * ‖η (ψ k + N₀) - θ‖ :=
      (hη_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_strict.tendsto_atTop)).eventually hrem_ε
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hrew : (tm (ψ k + N₀))⁻¹ • (γ (tm (ψ k + N₀)) - γ 0) - L (wm (ψ k + N₀)) =
        (tm (ψ k + N₀))⁻¹ • (T.param (η (ψ k + N₀)) - T.param θ - L (η (ψ k + N₀) - θ)) := by
      dsimp only [wm]
      rw [hη_eq, hγ0, map_smul, ← smul_sub]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htm_pos (ψ k + N₀)))]
    have h1 := mul_le_mul_of_nonneg_left (hK k hk) (inv_pos.mpr (htm_pos (ψ k + N₀))).le
    have h2 : (tm (ψ k + N₀))⁻¹ * ‖η (ψ k + N₀) - θ‖ = ‖wm (ψ k + N₀)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (htm_pos (ψ k + N₀)))]
    have h3 : ‖wm (ψ k + N₀)‖ ≤ R := (hN₀ (ψ k + N₀) (Nat.le_add_left N₀ _)).trans (le_max_left _ _)
    calc (tm (ψ k + N₀))⁻¹ * ‖T.param (η (ψ k + N₀)) - T.param θ - L (η (ψ k + N₀) - θ)‖
        ≤ (tm (ψ k + N₀))⁻¹ * ((ε / (R + 1)) * ‖η (ψ k + N₀) - θ‖) := h1
      _ = (ε / (R + 1)) * ‖wm (ψ k + N₀)‖ := by rw [← h2]; ring
      _ ≤ (ε / (R + 1)) * R := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ < (ε / (R + 1)) * (R + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hR1)
  have hslope_sub : Tendsto (fun k => (tm (ψ k + N₀))⁻¹ • (γ (tm (ψ k + N₀)) - γ 0)) atTop (nhds v) :=
    hslope_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_strict.tendsto_atTop)
  have hv_eq : v = L w₀ := by
    have hsub := hslope_sub.sub hLw₀_tend
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub herr_tend)
  exact ⟨w₀, hv_eq.symm⟩

/-- For any invariant embedded torus (`r ≥ 1`), the vector field `V` is tangent to `T` at every point. -/
lemma vectorField_mem_tangentAt {r : WithTop ℕ∞} (hr : 1 ≤ r) {d n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} (T : EmbeddedTorus r d n M) (hinv : IsInvariantSet V M T.carrier)
    (θ : Euc d) :
    V (T.param θ) ∈ T.tangentAt θ := by
  obtain ⟨γ, hγ0, hγ⟩ := hinv.2 (T.param θ) ⟨θ, rfl⟩
  have hd0 : HasDerivAt γ (V (T.param θ)) 0 := by simpa [hγ0] using (hγ 0).2
  exact deriv_mem_tangentAt_of_mem_carrier hr T hγ0 (fun t => (hγ t).1) hd0

/-! ### 2. Positive `C^∞` time-reparametrization `V' = m • V` -/

/-- Exact scalar time-change bijection for a trajectory `γ` under a positive bounded speed
multiplier `0 < m_min ≤ m (γ u) ≤ m_max`: constructs `τ : ℝ → ℝ` with `τ 0 = 0`,
`τ'(t) = m (γ (τ t))`, and `m_min * t ≤ τ t ≤ m_max * t` for `t ≥ 0`. -/
lemma exists_timeReparam_traj {n : ℕ} {m : Euc n → ℝ} {γ : ℝ → Euc n} {m_min m_max : ℝ}
    (hm_min : 0 < m_min) (hm_cont : Continuous (fun u => m (γ u)))
    (hm_bd : ∀ u : ℝ, m_min ≤ m (γ u) ∧ m (γ u) ≤ m_max) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧
      (∀ t : ℝ, HasDerivAt τ (m (γ (τ t))) t) ∧
      (∀ t : ℝ, 0 ≤ t → m_min * t ≤ τ t ∧ τ t ≤ m_max * t) ∧
      (∀ t : ℝ, |τ t| ≤ m_max * |t|) := by
  have hm_pos : ∀ u : ℝ, 0 < m (γ u) := fun u => lt_of_lt_of_le hm_min (hm_bd u).1
  have hm_max_pos : 0 < m_max := lt_of_lt_of_le hm_min ((hm_bd 0).1.trans (hm_bd 0).2)
  -- Define s(u) = ∫_0^u (m (γ r))⁻¹ dr
  let f : ℝ → ℝ := fun r => (m (γ r))⁻¹
  have hf_cont : Continuous f := hm_cont.inv₀ fun u => ne_of_gt (hm_pos u)
  let s : ℝ → ℝ := fun u => ∫ r in (0 : ℝ)..u, f r
  have hs0 : s 0 = 0 := intervalIntegral.integral_same
  have hs_deriv : ∀ u : ℝ, HasDerivAt s (f u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u)
      (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 u)) hf_cont.continuousAt
  have hf_bounds : ∀ u : ℝ, m_max⁻¹ ≤ f u ∧ f u ≤ m_min⁻¹ := fun u =>
    ⟨inv_anti₀ (hm_pos u) (hm_bd u).2, inv_anti₀ hm_min (hm_bd u).1⟩
  -- s is strictly increasing and surjective onto ℝ!
  have hs_strict : StrictMono s := strictMono_of_deriv_pos fun u => by
    rw [(hs_deriv u).deriv]; exact inv_pos.mpr (hm_pos u)
  have hs_lower : ∀ u : ℝ, 0 ≤ u → m_max⁻¹ * u ≤ s u ∧ s u ≤ m_min⁻¹ * u := by
    intro u hu
    have h1 := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u) (fun r _ => (hf_bounds r).1)
    have h2 := intervalIntegral.integral_mono_on hu
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 u) (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun r _ => (hf_bounds r).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hs_upper_neg : ∀ u : ℝ, u ≤ 0 → m_min⁻¹ * u ≤ s u ∧ s u ≤ m_max⁻¹ * u := by
    intro u hu
    have h1 := intervalIntegral.integral_mono_on hu
      (intervalIntegrable_const (μ := MeasureTheory.volume)) (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) u 0) (fun r _ => (hf_bounds r).1)
    have h2 := intervalIntegral.integral_mono_on hu
      (hf_cont.intervalIntegrable (μ := MeasureTheory.volume) u 0) (intervalIntegrable_const (μ := MeasureTheory.volume)) (fun r _ => (hf_bounds r).2)
    simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at h1 h2
    have hswap : s u = -∫ r in u..0, f r := intervalIntegral.integral_symm u 0
    rw [hswap]; exact ⟨by linarith, by linarith⟩
  have hs_surj : Function.Surjective s := by
    intro t
    have hcont_s : Continuous s := continuous_iff_continuousAt.mpr fun u => (hs_deriv u).continuousAt
    -- s(m_max * (|t| + 1)) ≥ |t| + 1 > t and s(-m_max * (|t| + 1)) ≤ -(|t| + 1) < t
    let R : ℝ := m_max * (|t| + 1)
    have hR_pos : 0 < R := by positivity
    have htop : t ≤ s R := by
      have h1 := (hs_lower R hR_pos.le).1
      have h2 : m_max⁻¹ * R = |t| + 1 := by dsimp only [R]; field_simp [ne_of_gt hm_max_pos]
      linarith [le_abs_self t]
    have hbot : s (-R) ≤ t := by
      have h1 := (hs_upper_neg (-R) (by linarith)).2
      have h2 : m_max⁻¹ * (-R) = -(|t| + 1) := by dsimp only [R]; field_simp [ne_of_gt hm_max_pos]
      linarith [neg_abs_le t]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont_s.continuousOn ⟨hbot, htop⟩
    exact ⟨u, hu⟩
  let e := Equiv.ofBijective s ⟨hs_strict.injective, hs_surj⟩
  let τ : ℝ → ℝ := e.symm
  have hsτ : ∀ t, s (τ t) = t := e.apply_symm_apply
  have hτs : ∀ u, τ (s u) = u := e.symm_apply_apply
  have hτ0 : τ 0 = 0 := by
    conv_lhs => rw [← hs0]
    exact hτs 0
  have hτ_strict : StrictMono τ := by
    intro t₁ t₂ hlt
    by_contra hge
    have hle : τ t₂ ≤ τ t₁ := le_of_not_gt hge
    have := hs_strict.monotone hle
    rw [hsτ, hsτ] at this
    linarith
  have hτ_cont : Continuous τ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let u := τ t
    have hlt1 : s (u - ε / 2) < t := by rw [← hsτ t]; exact hs_strict (by linarith)
    have hlt2 : t < s (u + ε / 2) := by rw [← hsτ t]; exact hs_strict (by linarith)
    let δ := min (t - s (u - ε / 2)) (s (u + ε / 2) - t)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    have ⟨ha, hb⟩ := abs_lt.mp ht'
    have h1 : s (u - ε / 2) < t' := by linarith [min_le_left (t - s (u - ε / 2)) (s (u + ε / 2) - t)]
    have h2 : t' < s (u + ε / 2) := by linarith [min_le_right (t - s (u - ε / 2)) (s (u + ε / 2) - t)]
    have hu1 : u - ε / 2 < τ t' := by
      have := hτ_strict h1; rwa [hτs] at this
    have hu2 : τ t' < u + ε / 2 := by
      have := hτ_strict h2; rwa [hτs] at this
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hτ_deriv : ∀ t : ℝ, HasDerivAt τ (m (γ (τ t))) t := by
    intro t
    have h1 := HasDerivAt.of_local_left_inverse hτ_cont.continuousAt
      (hs_deriv (τ t)) (ne_of_gt (inv_pos.mpr (hm_pos (τ t))))
      (Filter.Eventually.of_forall hsτ)
    simpa [f, inv_inv] using h1
  refine ⟨τ, hτ0, hτ_deriv, fun t ht => ?_, fun t => ?_⟩
  · have hτ_nonneg : 0 ≤ τ t := by rw [← hτ0]; exact hτ_strict.monotone ht
    have ⟨h1, h2⟩ := hs_lower (τ t) hτ_nonneg
    rw [hsτ] at h1 h2
    refine ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left h2 hm_min.le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_min), one_mul] at this
    · have := mul_le_mul_of_nonneg_left h1 hm_max_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_max_pos), one_mul] at this
  · by_cases ht0 : 0 ≤ t
    · have hτ_nonneg : 0 ≤ τ t := by rw [← hτ0]; exact hτ_strict.monotone ht0
      have h1 := (hs_lower (τ t) hτ_nonneg).1
      rw [hsτ] at h1
      rw [abs_of_nonneg hτ_nonneg, abs_of_nonneg ht0]
      have := mul_le_mul_of_nonneg_left h1 hm_max_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_max_pos), one_mul] at this
    · push Not at ht0
      have hτ_neg : τ t ≤ 0 := by rw [← hτ0]; exact hτ_strict.monotone ht0.le
      have h2 := (hs_upper_neg (τ t) hτ_neg).2
      rw [hsτ] at h2
      rw [abs_of_nonpos hτ_neg, abs_of_nonpos ht0.le]
      have := mul_le_mul_of_nonneg_left h2 hm_max_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hm_max_pos), one_mul] at this
      linarith

/-- Positive `C^∞` time-reparametrization preserves compact invariant sets. -/
theorem timeReparam_isInvariantSet {n : ℕ} {V : Euc n → Euc n} {m : Euc n → ℝ}
    (hm : ContDiff ℝ ∞ m) {M K : Set (Euc n)} (hK : IsCompact K)
    (hm_pos : ∀ x ∈ K, 0 < m x) (hinv : IsInvariantSet V M K) :
    IsInvariantSet (fun x => m x • V x) M K := by
  refine ⟨hinv.1, fun p hp => ?_⟩
  obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn ⟨p, hp⟩ hm.continuous.continuousOn
  obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ hm.continuous.continuousOn
  obtain ⟨γ, hγ0, hγ⟩ := hinv.2 p hp
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).2.continuousAt
  obtain ⟨τ, hτ0, hτ_deriv, _, _⟩ := exists_timeReparam_traj
    (hm_pos x_min hx_min) (hm.continuous.comp hγ_cont)
    (fun u => ⟨hmin (hγ u).1, hmax (hγ u).1⟩)
  refine ⟨fun t => γ (τ t), by dsimp only; rw [hτ0, hγ0], fun t => ⟨(hγ (τ t)).1, ?_⟩⟩
  simpa [Function.comp_def] using (hγ (τ t)).2.scomp t (hτ_deriv t)

/-- Positive `C^∞` time-reparametrization preserves local maximality of a nonempty compact set `K`. -/
theorem timeReparam_isLocallyMaximal {n : ℕ} {V : Euc n → Euc n} {m : Euc n → ℝ}
    (hm : ContDiff ℝ ∞ m) {M K : Set (Euc n)} (hK : IsCompact K) (hKne : K.Nonempty)
    (hm_pos : ∀ x ∈ K, 0 < m x) (hmax : IsLocallyMaximal V M K) :
    IsLocallyMaximal (fun x => m x • V x) M K := by
  obtain ⟨ε₀, hε₀, hloc⟩ := hmax
  obtain ⟨x_min, hx_min, hmin⟩ := hK.exists_isMinOn hKne hm.continuous.continuousOn
  obtain ⟨x_max, hx_max, hmax_m⟩ := hK.exists_isMaxOn hKne hm.continuous.continuousOn
  let c₀ : ℝ := m x_min
  have hc₀ : 0 < c₀ := hm_pos x_min hx_min
  -- By continuity of m on compact K, find δ > 0 such that infDist y K < δ → c₀ / 2 ≤ m y ≤ m x_max + 1!
  have hopen : IsOpen {y : Euc n | c₀ / 2 < m y ∧ m y < m x_max + 1} :=
    (isOpen_lt continuous_const hm.continuous).inter (isOpen_lt hm.continuous continuous_const)
  have hKsub : K ⊆ {y : Euc n | c₀ / 2 < m y ∧ m y < m x_max + 1} := fun y hy => by
    have h1 : c₀ ≤ m y := hmin hy
    have h2 : m y ≤ m x_max := hmax_m hy
    exact ⟨by linarith, by linarith⟩
  have hex_δ : ∃ δ > (0 : ℝ), ∀ y : Euc n, Metric.infDist y K < δ →
      c₀ / 2 < m y ∧ m y < m x_max + 1 := by
    have hpt : ∀ x ∈ K, ∃ r > 0, ball x (2 * r) ⊆ {y | c₀ / 2 < m y ∧ m y < m x_max + 1} := by
      intro x hx
      rcases Metric.isOpen_iff.mp hopen x (hKsub hx) with ⟨r, hr, hsub⟩
      exact ⟨r / 2, by linarith, by simpa [mul_div_cancel₀] using hsub⟩
    have hpt_all : ∀ x : Euc n, ∃ r > 0, x ∈ K →
        ball x (2 * r) ⊆ {y | c₀ / 2 < m y ∧ m y < m x_max + 1} := fun x => by
      by_cases hx : x ∈ K
      · obtain ⟨r, hr, hs⟩ := hpt x hx; exact ⟨r, hr, fun _ => hs⟩
      · exact ⟨1, zero_lt_one, fun h => (hx h).elim⟩
    choose r_of hr_pos hr_sub using hpt_all
    obtain ⟨s, hsK, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
      (fun x _ => isOpen_ball (x := x) (ε := r_of x))
      (fun x hx => mem_biUnion hx (mem_ball_self (hr_pos x)))
    let sf : Finset (Euc n) := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      rcases mem_iUnion₂.mp (hcov hx₀) with ⟨z, hz, _⟩
      exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
    let δ : ℝ := sf.inf' hsf_ne r_of
    refine ⟨δ, (Finset.lt_inf'_iff hsf_ne).mpr fun z _ => hr_pos z, fun y hy => ?_⟩
    obtain ⟨x, hxK, hxdist⟩ := hK.exists_infDist_eq_dist hKne y
    rw [hxdist] at hy
    rcases mem_iUnion₂.mp (hcov hxK) with ⟨z, hzs, hxz⟩
    have hδz : δ ≤ r_of z := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hzs)
    have hyz : y ∈ ball z (2 * r_of z) := by
      rw [mem_ball]
      linarith [dist_triangle y x z, mem_ball.mp hxz]
    exact hr_sub z (hsK hzs) hyz
  obtain ⟨δ, hδ, hδ_m⟩ := hex_δ
  refine ⟨min ε₀ δ, lt_min hε₀ hδ, fun γ hγ hnear t => ?_⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s => (hγ s).2.continuousAt
  have hm_inv_bd : ∀ u : ℝ, (m x_max + 1)⁻¹ ≤ (m (γ u))⁻¹ ∧ (m (γ u))⁻¹ ≤ (c₀ / 2)⁻¹ := by
    intro u
    have ⟨h1, h2⟩ := hδ_m (γ u) (lt_of_lt_of_le (hnear u) (min_le_right _ _))
    have hm_pos_u : 0 < m (γ u) := by linarith
    exact ⟨inv_anti₀ hm_pos_u h2.le, inv_anti₀ (by linarith) h1.le⟩
  obtain ⟨σ, hσ0, hσ_deriv, _, _⟩ := exists_timeReparam_traj
    (m := fun x => (m x)⁻¹) (γ := γ)
    (m_min := (m x_max + 1)⁻¹) (m_max := (c₀ / 2)⁻¹)
    (by
      have : 0 < m x_max + 1 := by linarith [hm_pos x_max hx_max]
      positivity)
    ((hm.continuous.comp hγ_cont).inv₀ fun u => by
      change m (γ u) ≠ 0
      exact ne_of_gt (by linarith [(hδ_m (γ u) (lt_of_lt_of_le (hnear u) (min_le_right _ _))).1]))
    hm_inv_bd
  have hσ_strict : StrictMono σ := strictMono_of_deriv_pos fun s => by
    rw [(hσ_deriv s).deriv]
    have hpos_s : 0 < m (γ (σ s)) := by linarith [(hδ_m (γ (σ s)) (lt_of_lt_of_le (hnear (σ s)) (min_le_right _ _))).1]
    exact inv_pos.mpr hpos_s
  have hσ_surj : Function.Surjective σ := by
    intro t₀
    have hcont_σ : Continuous σ := continuous_iff_continuousAt.mpr fun s => (hσ_deriv s).continuousAt
    have hmax1 : 0 < m x_max + 1 := by linarith [hm_pos x_max hx_max]
    let R : ℝ := (m x_max + 1) * (|t₀| + 1)
    have hR_pos : 0 < R := by positivity
    have htop : t₀ ≤ σ R := by
      have hmvt := exists_hasDerivAt_eq_slope σ (fun s => (m (γ (σ s)))⁻¹) hR_pos
        hcont_σ.continuousOn (fun s _ => hσ_deriv s)
      rcases hmvt with ⟨c, _, hc⟩
      rw [hσ0, sub_zero, sub_zero] at hc
      have h1 : (m x_max + 1)⁻¹ ≤ (m (γ (σ c)))⁻¹ := (hm_inv_bd (σ c)).1
      rw [hc, le_div_iff₀ hR_pos] at h1
      have h2 : (m x_max + 1)⁻¹ * R = |t₀| + 1 := by dsimp only [R]; field_simp [ne_of_gt hmax1]
      linarith [le_abs_self t₀]
    have hbot : σ (-R) ≤ t₀ := by
      have hmvt := exists_hasDerivAt_eq_slope σ (fun s => (m (γ (σ s)))⁻¹) (by linarith : -R < 0)
        hcont_σ.continuousOn (fun s _ => hσ_deriv s)
      rcases hmvt with ⟨c, _, hc⟩
      rw [hσ0, zero_sub, zero_sub, neg_neg] at hc
      have h1 : (m x_max + 1)⁻¹ ≤ (m (γ (σ c)))⁻¹ := (hm_inv_bd (σ c)).1
      rw [hc, le_div_iff₀ hR_pos] at h1
      have h2 : (m x_max + 1)⁻¹ * R = |t₀| + 1 := by dsimp only [R]; field_simp [ne_of_gt hmax1]
      linarith [neg_abs_le t₀]
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont_σ.continuousOn ⟨hbot, htop⟩
    exact ⟨s, hs⟩
  let η : ℝ → Euc n := fun s => γ (σ s)
  have hη_ode : ∀ s : ℝ, η s ∈ M ∧ HasDerivAt η (V (η s)) s := fun s => by
    refine ⟨(hγ (σ s)).1, ?_⟩
    have hc := (hγ (σ s)).2.scomp s (hσ_deriv s)
    have hm_ne : m (γ (σ s)) ≠ 0 := ne_of_gt (by
      linarith [(hδ_m (γ (σ s)) (lt_of_lt_of_le (hnear (σ s)) (min_le_right _ _))).1])
    simpa [η, Function.comp_def, smul_smul, inv_mul_cancel₀ hm_ne] using hc
  have hη_near : ∀ s : ℝ, Metric.infDist (η s) K < ε₀ := fun s =>
    lt_of_lt_of_le (hnear (σ s)) (min_le_left _ _)
  obtain ⟨s, hs⟩ := hσ_surj t
  rw [← hs]
  exact hloc η hη_ode hη_near s

/-- **Main Time-Reparametrization Theorem for Absolute `j`-Normal Attraction:**
If `T` is a `C^∞` embedded `d`-torus in `ℝⁿ` (`M = Set.univ`), `V` and `m` are `C^∞` on `ℝⁿ`
with `m > 0` on `T.carrier`, and `T` is absolutely `k`-normally attracting for `V` for ALL `k ≥ 1`,
then `T` is absolutely `j`-normally attracting for `V' = m • V` for ALL `j ≥ 1`! -/
theorem timeReparam_isAbsJNormallyAttracting_all {d n : ℕ}
    {V : Euc n → Euc n} (hV : ContDiff ℝ ∞ V) {m : Euc n → ℝ} (hm : ContDiff ℝ ∞ m)
    (T : EmbeddedTorus ∞ d n Set.univ)
    (hm_pos : ∀ x ∈ T.carrier, 0 < m x)
    (hnhi : ∀ k : ℕ, 1 ≤ k → IsAbsJNormallyAttracting V T k) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (fun x => m x • V x) T j := by
  intro j hj
  have hK : IsCompact T.carrier := T.isCompact_carrier
  have hKne : T.carrier.Nonempty := ⟨T.param 0, 0, rfl⟩
  obtain ⟨x_min, hx_min, hm_min_le⟩ := hK.exists_isMinOn hKne hm.continuous.continuousOn
  obtain ⟨x_max, hx_max, hm_max_ge⟩ := hK.exists_isMaxOn hKne hm.continuous.continuousOn
  set m_min := m x_min
  set m_max := m x_max
  have hm_min_pos : 0 < m_min := hm_pos x_min hx_min
  have hm_max_pos : 0 < m_max := lt_of_lt_of_le hm_min_pos (hm_min_le hx_max)
  -- Pick k ≥ 1 so large that j * m_max < k * m_min!
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((j : ℝ) * m_max / m_min)
  let k : ℕ := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hjk : (j : ℝ) * m_max < (k : ℝ) * m_min := by
    have h1 : (j : ℝ) * m_max / m_min < (k : ℝ) := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_left k₀ 1)
    exact (div_lt_iff₀ hm_min_pos).mp h1
  obtain ⟨Φ, C, lam, nu, hC, hlam, hnu, hkl, htang_bd, hnorm_bd⟩ := hnhi k hk1
  -- Extract canonical smooth flows for V and V' := m • V!
  have hinv_V : IsInvariantSet V Set.univ T.carrier :=
    ⟨subset_univ _, fun p hp => ⟨fun t => Φ.flow t p, Φ.flow_zero p hp, fun t => ⟨Φ.mem_inv t p hp, Φ.is_traj p hp t⟩⟩⟩
  have hV' : ContDiff ℝ ∞ (fun x => m x • V x) := hm.smul hV
  have hinv_V' : IsInvariantSet (fun x => m x • V x) Set.univ T.carrier :=
    timeReparam_isInvariantSet hm hK hm_pos hinv_V
  obtain ⟨Ψ, hΨ_eq, hΨ_smooth⟩ := localFlowAlong_of_isInvariantSet hV' hK hinv_V'
  obtain ⟨Φ_c, hΦc_eq, hΦc_smooth⟩ := localFlowAlong_of_isInvariantSet hV hK hinv_V
  -- Notice: for EVERY t and EVERY p ∈ T.carrier, Φ_c.flow and Φ.flow agree in a neighborhood of T.carrier
  -- (by ode_unique_Icc), so fderiv ℝ (Φ_c.flow t) p = fderiv ℝ (Φ.flow t) p!
  have hΦ_agree_deriv : ∀ (t : ℝ) (p : Euc n), p ∈ T.carrier →
      Φ_c.flow t p = Φ.flow t p ∧ fderiv ℝ (Φ_c.flow t) p = fderiv ℝ (Φ.flow t) p := by
    intro t p hp
    let T_hor : ℝ := |t| + 1
    obtain ⟨U₁, hU₁_open, hKU₁, h0₁, hode₁, _⟩ := Φ.local_ode T_hor (by positivity)
    obtain ⟨U₂, hU₂_open, hKU₂, h0₂, hode₂, _⟩ := Φ_c.local_ode T_hor (by positivity)
    let U := U₁ ∩ U₂
    have hU_open : IsOpen U := hU₁_open.inter hU₂_open
    have hpU : p ∈ U := ⟨hKU₁ hp, hKU₂ hp⟩
    have heq_U : ∀ x ∈ U, Φ_c.flow t x = Φ.flow t x := fun x hx =>
      ode_unique_Icc isOpen_univ (hV.of_le (by simp)).contDiffOn (by positivity : 0 ≤ T_hor)
        (fun _ _ => trivial) (fun _ _ => trivial)
        (hode₂ x hx.2) (hode₁ x hx.1) (by rw [h0₂ x hx.2, h0₁ x hx.1])
        t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    refine ⟨heq_U p hpU, ?_⟩
    exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU_open.mem_nhds hpU) heq_U)
  -- Express D(Ψ.flow t) p v = D(Φ.flow (τ_p t)) p v + c(t) • V (Ψ.flow t p) directly via
  -- the variational ODE + Gronwall (zero implicit function theorem needed!)
  have hM_dm : ∃ M_dm > (0 : ℝ), ∀ x ∈ T.carrier, ‖fderiv ℝ m x‖ ≤ M_dm := by
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
      ((hm.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero).continuousOn
    exact ⟨max M₀ 0 + 1, by positivity, fun x hx => by linarith [hM₀ x hx, le_max_left M₀ 0]⟩
  obtain ⟨M_dm, hM_dm_pos, hdm_bd⟩ := hM_dm
  have hM_V : ∃ M_V > (0 : ℝ), ∀ x ∈ T.carrier, ‖V x‖ ≤ M_V := by
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hV.continuous.continuousOn
    exact ⟨max M₀ 0 + 1, by positivity, fun x hx => by linarith [hM₀ x hx, le_max_left M₀ 0]⟩
  obtain ⟨M_V, hM_V_pos, hV_bd⟩ := hM_V
  -- Choose δ > 0 so that lam' = lam * m_max + δ satisfies j * lam' < nu * m_min!
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hj)
  have hgap : 0 < nu * m_min - (j : ℝ) * (lam * m_max) := by
    have h1 : (j : ℝ) * (lam * m_max) = lam * ((j : ℝ) * m_max) := by ring
    have h2 : lam * ((j : ℝ) * m_max) < lam * ((k : ℝ) * m_min) :=
      mul_lt_mul_of_pos_left hjk hlam
    have h3 : lam * ((k : ℝ) * m_min) = ((k : ℝ) * lam) * m_min := by ring
    have h4 : ((k : ℝ) * lam) * m_min < nu * m_min := mul_lt_mul_of_pos_right hkl hm_min_pos
    linarith
  let δ : ℝ := (nu * m_min - (j : ℝ) * (lam * m_max)) / (2 * (j : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let lam' : ℝ := lam * m_max + δ
  let nu' : ℝ := nu * m_min
  have hlam'_pos : 0 < lam' := by positivity
  have hnu'_pos : 0 < nu' := by positivity
  have hjl' : (j : ℝ) * lam' < nu' := by
    dsimp only [lam', nu', δ]
    have hcalc : (j : ℝ) * (lam * m_max + (nu * m_min - (j : ℝ) * (lam * m_max)) / (2 * (j : ℝ))) =
        ((j : ℝ) * (lam * m_max) + nu * m_min) / 2 := by field_simp; ring
    linarith
  let C' : ℝ := C + C * M_V * (m_max * M_dm / (m_min * δ))
  have hC'_pos : 0 < C' := by positivity
  -- Helper: variational ODE for any LocalFlowAlong of a global C^∞ vector field W!
  have hvar_ode : ∀ (W : Euc n → Euc n), ContDiff ℝ ∞ W →
      ∀ (F : LocalFlowAlong W Set.univ T.carrier),
        ∀ (p : Euc n) (_hp : p ∈ T.carrier) (v : Euc n) (T_hor : ℝ), 0 ≤ T_hor →
          ∀ t ∈ Icc (-T_hor) T_hor,
            HasDerivAt (fun s => fderiv ℝ (F.flow s) p v)
              (fderiv ℝ W (F.flow t p) (fderiv ℝ (F.flow t) p v)) t := by
    intro W hW F p hp v T_hor hT_hor t ht
    obtain ⟨U, hU_open, hKU, hF0, hF_ode, _⟩ := F.local_ode (T_hor + 1) (by linarith)
    have hW1 : ContDiffOn ℝ 1 W Set.univ := (hW.of_le (by simp)).contDiffOn
    have hB : ContinuousOn (fun s => fderiv ℝ W (F.flow s p)) (Icc (-(T_hor + 1)) (T_hor + 1)) :=
      ((hW.of_le (by simp)).continuous_fderiv one_ne_zero).continuousOn.comp
        (fun s hs => (hF_ode p (hKU hp) s hs).continuousAt.continuousWithinAt) (fun _ _ => Set.mem_univ _)
    obtain ⟨M, hM0, hMode⟩ := exists_linear_ode_sol (by linarith : 0 ≤ T_hor + 1) hB
    have hfd_eq : ∀ s ∈ Icc (-(T_hor + 1)) (T_hor + 1), fderiv ℝ (F.flow s) p = M s := fun s hs =>
      (hasFDerivAt_flow isOpen_univ hU_open hW1 (by linarith : 0 ≤ T_hor + 1) hF0
        (fun x hx r hr => ⟨trivial, hF_ode x hx r hr⟩) (hKU hp) hM0 hMode s hs).fderiv
    have ht_in : t ∈ Ioo (-(T_hor + 1)) (T_hor + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd_M : HasDerivAt (fun s => M s v) (fderiv ℝ W (F.flow t p) (M t v)) t := by
      simpa [ContinuousLinearMap.comp_apply] using
        (hMode t (Ioo_subset_Icc_self ht_in)).clm_apply (hasDerivAt_const t v)
    rw [hfd_eq t (Ioo_subset_Icc_self ht_in)]
    refine hd_M.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_in.1 ht_in.2] with s hs
    rw [hfd_eq s (Ioo_subset_Icc_self hs)]
  -- Core representation lemma: for every θ, t, v,
  --   fderiv (Ψ.flow t) (T.param θ) v = fderiv (Φ.flow (τ_p t)) (T.param θ) v + c(t) • V (Ψ.flow t (T.param θ))!
  have hrep : ∀ (θ : Euc d) (v : Euc n),
      ∃ τ_p : ℝ → ℝ, ∃ c : ℝ → ℝ,
        (∀ t : ℝ, Ψ.flow t (T.param θ) = Φ.flow (τ_p t) (T.param θ)) ∧
        (∀ t : ℝ, 0 ≤ t → m_min * t ≤ τ_p t ∧ τ_p t ≤ m_max * t) ∧
        (∀ t : ℝ, |τ_p t| ≤ m_max * |t|) ∧
        (∀ t : ℝ, fderiv ℝ (Ψ.flow t) (T.param θ) v =
          fderiv ℝ (Φ.flow (τ_p t)) (T.param θ) v + c t • V (Ψ.flow t (T.param θ))) ∧
        (∀ t : ℝ, c t = m (Ψ.flow t (T.param θ)) *
          ∫ s in (0 : ℝ)..t, (fderiv ℝ m (Ψ.flow s (T.param θ)) (fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v)) /
            m (Ψ.flow s (T.param θ))) := by
    intro θ v
    set p := T.param θ
    have hp : p ∈ T.carrier := ⟨θ, rfl⟩
    have hγ_cont : Continuous (fun u => Φ_c.flow u p) :=
      continuous_iff_continuousAt.mpr fun u => (Φ_c.is_traj p hp u).continuousAt
    obtain ⟨τ_p, hτp0, hτp_deriv, hτp_pos, hτp_abs⟩ := exists_timeReparam_traj
      hm_min_pos (hm.continuous.comp hγ_cont)
      (fun u => ⟨hm_min_le (Φ_c.mem_inv u p hp), hm_max_ge (Φ_c.mem_inv u p hp)⟩)
    have hΨ_eq_p : ∀ s : ℝ, Ψ.flow s p = Φ_c.flow (τ_p s) p := by
      intro s
      have h1 : ∀ u ∈ Icc (-|s|) |s|, HasDerivAt (fun r => Φ_c.flow (τ_p r) p)
          (m (Φ_c.flow (τ_p u) p) • V (Φ_c.flow (τ_p u) p)) u := fun u _ => by
        simpa [Function.comp_def] using (Φ_c.is_traj p hp (τ_p u)).scomp u (hτp_deriv u)
      exact ode_unique_Icc isOpen_univ (hV'.of_le (by simp)).contDiffOn (abs_nonneg s)
        (fun _ _ => trivial) (fun _ _ => trivial)
        (fun u _ => Ψ.is_traj p hp u) h1
        (by rw [Ψ.flow_zero p hp, hτp0, Φ_c.flow_zero p hp])
        s ⟨neg_abs_le s, le_abs_self s⟩
    have hΨ_eq_Φ : ∀ s : ℝ, Ψ.flow s p = Φ.flow (τ_p s) p := fun s => by
      rw [hΨ_eq_p s, (hΦ_agree_deriv (τ_p s) p hp).1]
    -- Define w(t), g(t), c(t), y(t)
    let w : ℝ → Euc n := fun t => fderiv ℝ (Φ.flow (τ_p t)) p v
    let g : ℝ → ℝ := fun s => (fderiv ℝ m (Ψ.flow s p) (w s)) / m (Ψ.flow s p)
    let c : ℝ → ℝ := fun t => m (Ψ.flow t p) * ∫ s in (0 : ℝ)..t, g s
    let y : ℝ → Euc n := fun t => w t + c t • V (Ψ.flow t p)
    -- Derivative of w(t) = fderiv (Φ.flow (τ_p t)) p v:
    have hw_deriv : ∀ t : ℝ, HasDerivAt w (m (Ψ.flow t p) • fderiv ℝ V (Ψ.flow t p) (w t)) t := by
      intro t
      have h1 := hvar_ode V hV Φ p hp v (|τ_p t| + 1) (by positivity) (τ_p t)
        ⟨by linarith [neg_abs_le (τ_p t)], by linarith [le_abs_self (τ_p t)]⟩
      have h2 := h1.scomp t (hτp_deriv t)
      rw [← hΨ_eq_p t, ← hΨ_eq_Φ t] at h2
      exact h2
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw_deriv t).continuousAt
    have hΨ_cont : Continuous (fun s => Ψ.flow s p) :=
      continuous_iff_continuousAt.mpr fun s => (Ψ.is_traj p hp s).continuousAt
    have hg_cont : Continuous g := by
      have hdm_cont : Continuous (fun s => fderiv ℝ m (Ψ.flow s p)) :=
        ((hm.of_le (by simp)).continuous_fderiv one_ne_zero).comp hΨ_cont
      have hnum : Continuous (fun s => fderiv ℝ m (Ψ.flow s p) (w s)) :=
        isBoundedBilinearMap_apply.continuous.comp (hdm_cont.prodMk hw_cont)
      exact hnum.div (hm.continuous.comp hΨ_cont) fun s => ne_of_gt (hm_pos _ (Ψ.mem_inv s p hp))
    -- Derivative of c(t): c'(t) = fderiv ℝ m (Ψ.flow t p) (y t)!
    have hc_deriv : ∀ t : ℝ, HasDerivAt c (fderiv ℝ m (Ψ.flow t p) (y t)) t := by
      intro t
      have hm_d : HasDerivAt (fun s => m (Ψ.flow s p))
          (fderiv ℝ m (Ψ.flow t p) (m (Ψ.flow t p) • V (Ψ.flow t p))) t :=
        ((hm.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (Ψ.is_traj p hp t)
      have hint_d : HasDerivAt (fun s => ∫ r in (0 : ℝ)..s, g r) (g t) t :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
          (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg_cont.continuousAt
      have hprod := hm_d.mul hint_d
      convert hprod using 1
      have hm_ne : m (Ψ.flow t p) ≠ 0 := ne_of_gt (hm_pos _ (Ψ.mem_inv t p hp))
      simp only [y, c, g, map_add, map_smul, smul_eq_mul]
      field_simp [hm_ne]; ring
    -- Derivative of y(t): y'(t) = fderiv ℝ (fun x => m x • V x) (Ψ.flow t p) (y t)!
    have hy_deriv : ∀ t : ℝ, HasDerivAt y (fderiv ℝ (fun x => m x • V x) (Ψ.flow t p) (y t)) t := by
      intro t
      have hV_d : HasDerivAt (fun s => V (Ψ.flow s p))
          (fderiv ℝ V (Ψ.flow t p) (m (Ψ.flow t p) • V (Ψ.flow t p))) t :=
        ((hV.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t (Ψ.is_traj p hp t)
      have hsum := (hw_deriv t).add ((hc_deriv t).smul hV_d)
      have hfd_V' : HasFDerivAt (fun x => m x • V x)
          (m (Ψ.flow t p) • fderiv ℝ V (Ψ.flow t p) +
            (fderiv ℝ m (Ψ.flow t p)).smulRight (V (Ψ.flow t p))) (Ψ.flow t p) :=
        (((hm.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt).smul
          (((hV.of_le (by simp)).differentiable one_ne_zero _).hasFDerivAt)
      convert hsum using 1
      rw [hfd_V'.fderiv]
      change m (Ψ.flow t p) • (fderiv ℝ V (Ψ.flow t p)) (y t) +
          ((fderiv ℝ m (Ψ.flow t p)) (y t)) • V (Ψ.flow t p) =
        m (Ψ.flow t p) • (fderiv ℝ V (Ψ.flow t p)) (w t) +
          (c t • (fderiv ℝ V (Ψ.flow t p)) (m (Ψ.flow t p) • V (Ψ.flow t p)) +
            ((fderiv ℝ m (Ψ.flow t p)) (y t)) • V (Ψ.flow t p))
      simp only [y, map_add, map_smul, smul_add, smul_smul]
      rw [mul_comm (c t) (m (Ψ.flow t p))]
      abel
    -- Compare u(t) = fderiv (Ψ.flow t) p v and y(t) via two-sided Gronwall!
    have hu_eq_y : ∀ t : ℝ, fderiv ℝ (Ψ.flow t) p v = y t := by
      intro t
      let T_hor : ℝ := |t| + 1
      let u : ℝ → Euc n := fun s => fderiv ℝ (Ψ.flow s) p v
      have hu_deriv : ∀ s ∈ Icc (-T_hor) T_hor,
          HasDerivAt u (fderiv ℝ (fun x => m x • V x) (Ψ.flow s p) (u s)) s :=
        fun s hs => hvar_ode (fun x => m x • V x) hV' Ψ p hp v T_hor (by positivity) s hs
      have hu0 : u 0 = v := by
        obtain ⟨U, hU_open, hKU, h0, _, _⟩ := Ψ.local_ode 1 zero_lt_one
        have heq : Ψ.flow 0 =ᶠ[𝓝 p] id := Filter.eventually_of_mem (hU_open.mem_nhds (hKU hp)) h0
        dsimp only [u]; rw [heq.fderiv_eq, fderiv_id]; rfl
      have hw0 : w 0 = v := by
        obtain ⟨U, hU_open, hKU, h0, _, _⟩ := Φ.local_ode 1 zero_lt_one
        have heq : Φ.flow 0 =ᶠ[𝓝 p] id := Filter.eventually_of_mem (hU_open.mem_nhds (hKU hp)) h0
        dsimp only [w]; rw [hτp0, heq.fderiv_eq, fderiv_id]; rfl
      have hy0 : y 0 = v := by simp [y, c, hw0]
      obtain ⟨K_val, hK_val⟩ := (isCompact_Icc (a := -T_hor) (b := T_hor)).exists_bound_of_continuousOn
        (((hV'.of_le (by simp)).continuous_fderiv one_ne_zero).comp hΨ_cont).continuousOn
      let K : ℝ := max K_val 0
      have hdiff_deriv : ∀ s ∈ Icc (-T_hor) T_hor,
          HasDerivAt (fun r => u r - y r)
            (fderiv ℝ (fun x => m x • V x) (Ψ.flow s p) (u s - y s)) s := fun s hs => by
        rw [map_sub]
        exact (hu_deriv s hs).sub (hy_deriv s)
      have hdiff_cont : ContinuousOn (fun r => u r - y r) (Icc (-T_hor) T_hor) :=
        fun s hs => (hdiff_deriv s hs).continuousAt.continuousWithinAt
      have hgron := norm_le_gronwall_abs (by positivity : 0 ≤ T_hor) hdiff_cont hdiff_deriv
        (by rw [hu0, hy0, sub_self, norm_zero])
        (fun s hs => by
          rw [add_zero]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hK_val s hs).trans (le_max_left K_val (0 : ℝ))) (norm_nonneg _)))
        t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      have hgb0 : gronwallBound 0 K 0 |t| = 0 := by unfold gronwallBound; split_ifs <;> simp
      rw [hgb0] at hgron
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)
    exact ⟨τ_p, c, hΨ_eq_Φ, hτp_pos, hτp_abs, hu_eq_y, fun _ => rfl⟩
  -- Assemble IsAbsJNormallyAttracting for V' = m • V with (Ψ, C', lam', nu')!
  refine ⟨Ψ, C', lam', nu', hC'_pos, hlam'_pos, hnu'_pos, hjl', ?_, ?_⟩
  · -- Tangential bound: ‖fderiv (Ψ.flow t) (T.param θ) v‖ ≤ C' * exp (lam' * |t|) * ‖v‖
    intro t θ v hv
    obtain ⟨τ_p, c, hΨ_eq, _, hτp_abs, hrep_t, hc_eq⟩ := hrep θ v
    rw [hrep_t t]
    have hw_bd : ∀ s : ℝ, ‖fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v‖ ≤
        C * Real.exp (lam * m_max * |s|) * ‖v‖ := fun s => by
      have h1 := htang_bd (τ_p s) θ v hv
      have h2 : Real.exp (lam * |τ_p s|) ≤ Real.exp (lam * m_max * |s|) := by
        rw [mul_assoc]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hτp_abs s) hlam.le)
      exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (norm_nonneg v))
    have hc_bd : |c t| ≤ (m_max * M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) * |t| := by
      rw [hc_eq t, abs_mul, abs_of_pos (hm_pos _ (Ψ.mem_inv t _ ⟨θ, rfl⟩))]
      have hconst_bd : ∀ s ∈ uIoc 0 t,
          ‖(fderiv ℝ m (Ψ.flow s (T.param θ)) (fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v)) /
            m (Ψ.flow s (T.param θ))‖ ≤
          (M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) := by
        intro s hs
        have hs_abs : |s| ≤ |t| := by
          rcases le_total 0 t with ht0 | ht0
          · rw [uIoc_of_le ht0] at hs
            rw [abs_of_pos hs.1, abs_of_nonneg ht0]; exact hs.2
          · rw [uIoc_of_ge ht0] at hs
            rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
        have hm_ge : m_min ≤ m (Ψ.flow s (T.param θ)) := hm_min_le (Ψ.mem_inv s _ ⟨θ, rfl⟩)
        have hdm_le : ‖fderiv ℝ m (Ψ.flow s (T.param θ))‖ ≤ M_dm := hdm_bd _ (Ψ.mem_inv s _ ⟨θ, rfl⟩)
        have hexp_le : Real.exp (lam * m_max * |s|) ≤ Real.exp (lam * m_max * |t|) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_abs (by positivity))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (hm_pos _ (Ψ.mem_inv s _ ⟨θ, rfl⟩))]
        calc |fderiv ℝ m (Ψ.flow s (T.param θ)) (fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v)| /
                m (Ψ.flow s (T.param θ))
            ≤ (‖fderiv ℝ m (Ψ.flow s (T.param θ))‖ * ‖fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v‖) / m_min := by
              refine div_le_div₀ (by positivity) ?_ hm_min_pos hm_ge
              simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
                (fderiv ℝ m (Ψ.flow s (T.param θ))) (fderiv ℝ (Φ.flow (τ_p s)) (T.param θ) v)
          _ ≤ (M_dm * (C * Real.exp (lam * m_max * |t|) * ‖v‖)) / m_min := by
              refine div_le_div_of_nonneg_right ?_ hm_min_pos.le
              refine mul_le_mul hdm_le ?_ (norm_nonneg _) hM_dm_pos.le
              exact (hw_bd s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hC.le) (norm_nonneg v))
          _ = (M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) := by ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hconst_bd
      rw [Real.norm_eq_abs, sub_zero] at hint_le
      have hm_le : m (Ψ.flow t (T.param θ)) ≤ m_max := hm_max_ge (Ψ.mem_inv t _ ⟨θ, rfl⟩)
      calc m (Ψ.flow t (T.param θ)) * |∫ s in (0 : ℝ)..t, _|
          ≤ m_max * ((M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) * |t|) :=
            mul_le_mul hm_le hint_le (abs_nonneg _) hm_max_pos.le
        _ = (m_max * M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) * |t| := by ring
    -- Use |t| ≤ exp (δ * |t|) / δ and 1 ≤ exp (δ * |t|)!
    have ht_exp : |t| ≤ Real.exp (δ * |t|) / δ := by
      rw [le_div_iff₀ hδ_pos]
      have := Real.add_one_le_exp (δ * |t|)
      linarith
    have h1_exp : (1 : ℝ) ≤ Real.exp (δ * |t|) := Real.one_le_exp (by positivity)
    have hexp_prod : Real.exp (lam * m_max * |t|) * Real.exp (δ * |t|) = Real.exp (lam' * |t|) := by
      rw [← Real.exp_add]; congr 1; dsimp only [lam']; ring
    calc ‖fderiv ℝ (Φ.flow (τ_p t)) (T.param θ) v + c t • V (Ψ.flow t (T.param θ))‖
        ≤ ‖fderiv ℝ (Φ.flow (τ_p t)) (T.param θ) v‖ + ‖c t • V (Ψ.flow t (T.param θ))‖ := norm_add_le _ _
      _ = ‖fderiv ℝ (Φ.flow (τ_p t)) (T.param θ) v‖ + |c t| * ‖V (Ψ.flow t (T.param θ))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ C * Real.exp (lam * m_max * |t|) * ‖v‖ +
          ((m_max * M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) * |t|) * M_V := by
          refine add_le_add (hw_bd t) ?_
          exact mul_le_mul hc_bd (hV_bd _ (Ψ.mem_inv t _ ⟨θ, rfl⟩)) (norm_nonneg _) (by positivity)
      _ ≤ C * (Real.exp (lam * m_max * |t|) * Real.exp (δ * |t|)) * ‖v‖ +
          (m_max * M_dm / m_min) * (C * Real.exp (lam * m_max * |t|) * ‖v‖) * (Real.exp (δ * |t|) / δ) * M_V := by
          refine add_le_add ?_ ?_
          · have h1 := mul_le_mul_of_nonneg_left h1_exp (Real.exp_pos (lam * m_max * |t|)).le
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC.le) (norm_nonneg v)
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_exp (by positivity)) hM_V_pos.le
      _ = C' * Real.exp (lam' * |t|) * ‖v‖ := by
          rw [← hexp_prod]; dsimp only [C']; field_simp [ne_of_gt hm_min_pos, ne_of_gt hδ_pos]
  · -- Normal contraction bound: c(t) • V (Ψ.flow t (T.param θ)) vanishes in quotNorm!
    intro t ht θ v hv
    obtain ⟨τ_p, c, hΨ_eq, hτp_pos, _, hrep_t, _⟩ := hrep θ v
    rw [hrep_t t]
    -- V (Ψ.flow t (T.param θ)) ∈ T.tangentSpace (Ψ.flow t (T.param θ))!
    have hV_tang : V (Ψ.flow t (T.param θ)) ∈ T.tangentSpace (Ψ.flow t (T.param θ)) := by
      rcases Ψ.mem_inv t (T.param θ) ⟨θ, rfl⟩ with ⟨θ', hθ'⟩
      rw [← hθ', T.tangentSpace_param θ']
      exact vectorField_mem_tangentAt (by simp) T hinv_V θ'
    rw [quotNorm_add_smul_mem _ _ (c t) hV_tang, hΨ_eq t]
    have h1 := hnorm_bd (τ_p t) (by linarith [(hτp_pos t ht).1, mul_nonneg hm_min_pos.le ht]) θ v hv
    have hexp : Real.exp (-nu * τ_p t) ≤ Real.exp (-nu' * t) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp only [nu']
      have hge := (hτp_pos t ht).1
      nlinarith
    have hC_le : C ≤ C' := by dsimp only [C']; linarith [show 0 ≤ C * M_V * (m_max * M_dm / (m_min * δ)) by positivity]
    calc quotNorm (T.tangentSpace (Φ.flow (τ_p t) (T.param θ)))
            (fderiv ℝ (Φ.flow (τ_p t)) (T.param θ) v)
        ≤ C * Real.exp (-nu * τ_p t) * quotNorm (T.tangentAt θ) v := h1
      _ ≤ C' * Real.exp (-nu' * t) * quotNorm (T.tangentAt θ) v := by
          refine mul_le_mul_of_nonneg_right ?_ (quotNorm_nonneg _ _)
          exact mul_le_mul hC_le hexp (Real.exp_pos _).le hC'_pos.le

end AttractingTori.Proofs.FlowTransfer