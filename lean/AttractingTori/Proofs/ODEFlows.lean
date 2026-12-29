-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.ODEFlows

open scoped ContDiff Topology
open Set Metric Filter AttractingTori

/-!
# Smooth ODE flows, Gronwall bounds, and `LocalFlowAlong`

This file provides the ODE infrastructure needed across Sections 2, 3, 4, 5, and 6:
1. `PolyVectorField.contDiff`: every polynomial vector field is `C^∞` (`ContDiff ℝ ∞`).
2. `norm_le_gronwall_abs`: two-sided (`[-T, T]`) Gronwall bound.
3. `ode_unique_Icc`: uniqueness of solutions on `[-T, T]` for `C^1` vector fields on an open set.
4. `exists_flow_on_compact`: given a `C^1` vector field `V` on an open set `W` and a compact set
   `K ⊆ W` whose points have trajectories on `[-T, T]` inside `W`, constructs a unique local flow
   `Φ` on `[-T, T] × U` for an open neighborhood `U ⊇ K`.
5. `hasFDerivAt_flow` and `contDiffOn_flow`: variational derivative `D_x Φ_t(x)` solving the
   linear variational ODE `M' = DV(Φ) ∘ M`, and inductive bootstrap to `ContDiffOn ℝ k` / `∞`
   via the augmented autonomous ODE `(V(x), DV(x) ∘ A)` on `E × (E →L[ℝ] E)`.
6. `localFlowAlong_of_isInvariantSet`: every compact invariant set `K` of a `C^∞` vector field
   admits a `LocalFlowAlong` whose local flows are `ContDiffOn ℝ ∞`.
-/

/-! ### 1. Polynomial vector fields are `C^∞` -/

lemma contDiff_mvPoly_eval {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : Euc n => MvPolynomial.eval (fun j => x.ofLp j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hproj : ContDiff ℝ ∞ (fun x : Euc n => x.ofLp i) :=
      (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).contDiff
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul hproj

/-- Every polynomial vector field `P : PolyVectorField n` has `C^∞` evaluation `P.eval`. -/
theorem PolyVectorField.contDiff {n : ℕ} (P : PolyVectorField n) :
    ContDiff ℝ ∞ P.eval := by
  have hpi : ContDiff ℝ ∞ (fun x : Euc n => fun i : Fin n => MvPolynomial.eval (fun j => x.ofLp j) (P.comps i)) :=
    contDiff_pi.mpr fun i => contDiff_mvPoly_eval (P.comps i)
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp hpi

/-! ### 2. Two-sided Gronwall inequality and ODE uniqueness -/

/-- Two-sided Gronwall bound on `[-T, T]`: if `‖f 0‖ ≤ δ` and `‖f' t‖ ≤ K * ‖f t‖ + ε` on `[-T, T]`,
then `‖f t‖ ≤ gronwallBound δ K ε |t|` for all `t ∈ [-T, T]`. -/
theorem norm_le_gronwall_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {δ K ε T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc (-T) T))
    (hf' : ∀ t ∈ Icc (-T) T, HasDerivAt f (f' t) t)
    (h0 : ‖f 0‖ ≤ δ)
    (hbound : ∀ t ∈ Icc (-T) T, ‖f' t‖ ≤ K * ‖f t‖ + ε) :
    ∀ t ∈ Icc (-T) T, ‖f t‖ ≤ gronwallBound δ K ε |t| := by
  intro t ht
  by_cases ht0 : 0 ≤ t
  · rw [abs_of_nonneg ht0]
    have hsub : Icc 0 T ⊆ Icc (-T) T := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hres := norm_le_gronwallBound_of_norm_deriv_right_le
      (hf.mono hsub)
      (fun x hx => (hf' x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt)
      h0
      (fun x hx => hbound x (hsub (Ico_subset_Icc_self hx)))
      t ⟨ht0, ht.2⟩
    simpa [sub_zero] using hres
  · push Not at ht0
    rw [abs_of_neg ht0]
    let g : ℝ → E := fun s => f (-s)
    let g' : ℝ → E := fun s => -f' (-s)
    have hneg_mem : ∀ x ∈ Icc 0 T, -x ∈ Icc (-T) T := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hg_cont : ContinuousOn g (Icc 0 T) :=
      hf.comp continuous_neg.continuousOn (fun x hx => hneg_mem x hx)
    have hg_deriv : ∀ x ∈ Ico 0 T, HasDerivWithinAt g (g' x) (Ici x) x := by
      intro x hx
      have h1 := (hf' (-x) (hneg_mem x (Ico_subset_Icc_self hx))).scomp x (hasDerivAt_neg x)
      simpa [g, g', Function.comp_def] using h1.hasDerivWithinAt
    have hg_bound : ∀ x ∈ Ico 0 T, ‖g' x‖ ≤ K * ‖g x‖ + ε := by
      intro x hx
      simp only [g, g', norm_neg]
      exact hbound (-x) (hneg_mem x (Ico_subset_Icc_self hx))
    have hres := norm_le_gronwallBound_of_norm_deriv_right_le
      hg_cont hg_deriv (by simpa [g] using h0) hg_bound (-t) ⟨by linarith, by linarith [ht.1]⟩
    simpa [g, sub_zero] using hres

/-- A `C^1` function on an open set `W` is Lipschitz on every compact subset `K ⊆ W`. -/
lemma lipschitzOnWith_of_contDiffOn_one_compact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : E → F} {W K : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ r > (0 : ℝ), ∃ L : NNReal,
      (∀ x ∈ K, closedBall x r ⊆ W) ∧
      (∀ x ∈ K, LipschitzOnWith L V (closedBall x r)) := by
  -- For each x ∈ K, since W is open and V is C^1 on W, there is a small ball where ‖fderiv V‖ is bounded.
  have hloc : ∀ x ∈ K, ∃ r > (0 : ℝ), ∃ C : NNReal,
      closedBall x (2 * r) ⊆ W ∧ ∀ y ∈ closedBall x (2 * r), ‖fderiv ℝ V y‖ ≤ C := by
    intro x hx
    have hcont : ContinuousAt (fderiv ℝ V) x :=
      ((hV.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt (hW.mem_nhds (hKW hx)))
    have hball_W : ∃ r₁ > 0, closedBall x r₁ ⊆ W := by
      rcases Metric.isOpen_iff.mp hW x (hKW hx) with ⟨ε, hε, hsub⟩
      exact ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans hsub⟩
    obtain ⟨r₁, hr₁, hsub₁⟩ := hball_W
    rcases Metric.continuousAt_iff.mp hcont 1 zero_lt_one with ⟨r₂, hr₂, hclose⟩
    let r : ℝ := min (r₁ / 2) (r₂ / 4)
    have hr : 0 < r := lt_min (by linarith) (by linarith)
    refine ⟨r, hr, ⟨‖fderiv ℝ V x‖ + 1, by positivity⟩, ?_, ?_⟩
    · exact (closedBall_subset_closedBall (by
        have := min_le_left (r₁ / 2) (r₂ / 4); linarith)).trans hsub₁
    · intro y hy
      have hy2 : dist y x < r₂ := by
        have hle : dist y x ≤ 2 * r := mem_closedBall.mp hy
        have := min_le_right (r₁ / 2) (r₂ / 4)
        linarith
      have hfd := hclose hy2
      rw [dist_eq_norm] at hfd
      have := norm_sub_norm_le (fderiv ℝ V y) (fderiv ℝ V x)
      exact_mod_cast (by linarith : ‖fderiv ℝ V y‖ ≤ ‖fderiv ℝ V x‖ + 1)
  have hloc_all : ∀ x : E, ∃ r > (0 : ℝ), ∃ C : NNReal,
      x ∈ K → closedBall x (2 * r) ⊆ W ∧ ∀ y ∈ closedBall x (2 * r), ‖fderiv ℝ V y‖ ≤ C := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨r, hr, C, h1, h2⟩ := hloc x hx
      exact ⟨r, hr, C, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, zero_lt_one, 0, fun h => (hx h).elim⟩
  choose r_of hr_pos C_of hsub_of using hloc_all
  -- Compactness of K gives finite subcover by balls ball x (r_of x)
  obtain ⟨s, hsK, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun x _ => isOpen_ball (x := x) (ε := r_of x))
    (fun x hx => mem_biUnion hx (mem_ball_self (hr_pos x)))
  let sf : Finset E := hs_fin.toFinset
  by_cases hKne : K.Nonempty
  · have hs_ne : sf.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      rcases mem_iUnion₂.mp (hcov hx₀) with ⟨y, hy, _⟩
      exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
    let r : ℝ := sf.inf' hs_ne (fun y => r_of y)
    let L : NNReal := sf.sup' hs_ne (fun y => C_of y)
    have hr_p : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun y _ => hr_pos y
    refine ⟨r, hr_p, L, ?_, ?_⟩
    · intro x hx
      rcases mem_iUnion₂.mp (hcov hx) with ⟨y, hys, hxy⟩
      have hry : r ≤ r_of y := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hys)
      have hinc : closedBall x r ⊆ closedBall y (2 * r_of y) := by
        intro z hz
        rw [mem_closedBall] at hz ⊢
        have hxy' : dist x y < r_of y := mem_ball.mp hxy
        linarith [dist_triangle z x y]
      exact hinc.trans (hsub_of y (hsK hys)).1
    · intro x hx
      rcases mem_iUnion₂.mp (hcov hx) with ⟨y, hys, hxy⟩
      have hry : r ≤ r_of y := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hys)
      have hCy : C_of y ≤ L := Finset.le_sup' _ (hs_fin.mem_toFinset.mpr hys)
      have hinc : closedBall x r ⊆ closedBall y (2 * r_of y) := by
        intro z hz
        rw [mem_closedBall] at hz ⊢
        have hxy' : dist x y < r_of y := mem_ball.mp hxy
        linarith [dist_triangle z x y]
      refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
        (fun z hz => (hV.differentiableOn one_ne_zero z ((hsub_of y (hsK hys)).1 (hinc hz))).differentiableAt
          (hW.mem_nhds ((hsub_of y (hsK hys)).1 (hinc hz))))
        (fun z hz => ?_) (convex_closedBall x r)
      have h1 := (hsub_of y (hsK hys)).2 z (hinc hz)
      exact le_trans (by exact_mod_cast h1) hCy
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, zero_lt_one, 0, fun _ h => h.elim, fun _ h => h.elim⟩

/-- Uniqueness of ODE solutions on `[-T, T]` for a `C^1` vector field on an open set `W`. -/
theorem ode_unique_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Icc (-T) T, γ₁ t ∈ W)
    (h2_mem : ∀ t ∈ Icc (-T) T, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Icc (-T) T, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc (-T) T, HasDerivAt γ₂ (V (γ₂ t)) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Icc (-T) T, γ₁ t = γ₂ t := by
  have h1_cont : ContinuousOn γ₁ (Icc (-T) T) := fun t ht => (h1_ode t ht).continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn γ₂ (Icc (-T) T) := fun t ht => (h2_ode t ht).continuousAt.continuousWithinAt
  let K : Set E := γ₁ '' Icc (-T) T ∪ γ₂ '' Icc (-T) T
  have hK_comp : IsCompact K := (isCompact_Icc.image_of_continuousOn h1_cont).union
    (isCompact_Icc.image_of_continuousOn h2_cont)
  have hKW : K ⊆ W := Set.union_subset
    (Set.image_subset_iff.mpr h1_mem) (Set.image_subset_iff.mpr h2_mem)
  obtain ⟨r, hr, L, _, hLip⟩ := lipschitzOnWith_of_contDiffOn_one_compact hW hV hK_comp hKW
  -- Let S = {t ∈ Icc (-T) T | γ₁ t = γ₂ t}. Since γ₁, γ₂ are continuous, S is closed in Icc (-T) T;
  -- we show S = Icc (-T) T by checking forward on [0, T] and backward on [-T, 0] using clopenness!
  have h_pos : ∀ t ∈ Icc 0 T, γ₁ t = γ₂ t := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | γ₁ t ≠ γ₂ t}
    have hSne : S.Nonempty := by rcases hnot with ⟨t, ht, hne⟩; exact ⟨t, ht, hne⟩
    have hSbd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    set t₀ := sInf S
    have ht₀_mem : t₀ ∈ Icc 0 T := by
      refine ⟨le_csInf hSne (fun t ht => ht.1.1), ?_⟩
      rcases hSne with ⟨t, ht⟩
      exact (csInf_le hSbd ht).trans ht.1.2
    have ht₀_eq : γ₁ t₀ = γ₂ t₀ := by
      by_cases ht0 : t₀ = 0
      · rw [ht0]; exact h0
      · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht0)
        -- For every s ∈ [0, t₀), γ₁ s = γ₂ s; by continuity at t₀, γ₁ t₀ = γ₂ t₀!
        have h_left : ∀ s ∈ Ico 0 t₀, γ₁ s = γ₂ s := by
          intro s hs
          by_contra hne
          have hsS : s ∈ S := ⟨⟨hs.1, le_trans hs.2.le ht₀_mem.2⟩, hne⟩
          exact not_lt_of_ge (csInf_le hSbd hsS) hs.2
        have hlim1 : Tendsto γ₁ (𝓝[<] t₀) (nhds (γ₁ t₀)) :=
          (h1_ode t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto γ₂ (𝓝[<] t₀) (nhds (γ₂ t₀)) :=
          (h2_ode t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hev : γ₁ =ᶠ[𝓝[<] t₀] γ₂ := by
          filter_upwards [Ioo_mem_nhdsLT ht0_pos] with s hs
          exact h_left s ⟨hs.1.le, hs.2⟩
        exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
    -- Since γ₁ t₀ = γ₂ t₀ ∈ K, on a small interval [t₀, t₀ + δ] both stay in closedBall (γ₁ t₀) r!
    have hsub_cont : ContinuousAt (fun t => dist (γ₁ t) (γ₁ t₀)) t₀ :=
      (h1_ode t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.dist continuousAt_const
    have hsub_cont2 : ContinuousAt (fun t => dist (γ₂ t) (γ₁ t₀)) t₀ :=
      (h2_ode t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.dist continuousAt_const
    have hball1 : ∀ᶠ t in 𝓝 t₀, dist (γ₁ t) (γ₁ t₀) < r :=
      hsub_cont.eventually (by simpa [dist_self] using gt_mem_nhds hr)
    have hball2 : ∀ᶠ t in 𝓝 t₀, dist (γ₂ t) (γ₁ t₀) < r :=
      hsub_cont2.eventually (by simpa [ht₀_eq, dist_self] using gt_mem_nhds hr)
    obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff.mp (hball1.and hball2)
    have h_eq_loc : ∀ t ∈ Icc t₀ (min T (t₀ + δ / 2)), γ₁ t = γ₂ t := by
      have hsub_Icc : Icc t₀ (min T (t₀ + δ / 2)) ⊆ Icc (-T) T :=
        fun t ht => ⟨by linarith [ht.1, ht₀_mem.1], le_trans ht.2 (min_le_left _ _)⟩
      have hdiff_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := (L : ℝ))
        (a := t₀) (b := min T (t₀ + δ / 2))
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
          have hmem1 : γ₁ t ∈ closedBall (γ₁ t₀) r := mem_closedBall.mpr hb1.le
          have hmem2 : γ₂ t ∈ closedBall (γ₁ t₀) r := mem_closedBall.mpr hb2.le
          have hK0 : γ₁ t₀ ∈ K := Or.inl ⟨t₀, ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩, rfl⟩
          have hLip0 := (hLip (γ₁ t₀) hK0).dist_le_mul (γ₁ t) hmem1 (γ₂ t) hmem2
          simpa [dist_eq_norm] using hLip0)
      intro t ht
      exact sub_eq_zero.mp (hdiff_zero t ht)
    -- Contradiction: t₀ < min T (t₀ + δ / 2) is impossible (else sInf S ≥ min T (t₀ + δ / 2)),
    -- and t₀ = T is impossible (else S ⊆ {T}, contradicting γ₁ T = γ₂ T)!
    by_cases htT : t₀ = T
    · have : ∀ s ∈ S, s = T := fun s hs => le_antisymm hs.1.2 (htT ▸ csInf_le hSbd hs)
      rcases hSne with ⟨s, hs⟩
      rw [this s hs] at hs
      exact hs.2 (htT ▸ ht₀_eq)
    · have ht₀_lt : t₀ < min T (t₀ + δ / 2) := lt_min (lt_of_le_of_ne ht₀_mem.2 htT) (by linarith)
      obtain ⟨s, hsS, hs_lt⟩ := Real.lt_sInf_add_pos hSne (sub_pos.mpr ht₀_lt)
      have hs_ge : t₀ ≤ s := csInf_le hSbd hsS
      have hs_le : s ≤ min T (t₀ + δ / 2) := by linarith
      exact hsS.2 (h_eq_loc s ⟨hs_ge, hs_le⟩)
  -- Same argument on [-T, 0] by reversing time
  have h_neg : ∀ t ∈ Icc (-T) 0, γ₁ t = γ₂ t := by
    -- Apply h_pos to t ↦ γ₁(-t) and t ↦ γ₂(-t) for vector field -V!
    let γ₁' : ℝ → E := fun t => γ₁ (-t)
    let γ₂' : ℝ → E := fun t => γ₂ (-t)
    have hVneg : ContDiffOn ℝ 1 (fun x => -V x) W := hV.neg
    have h1_mem' : ∀ t ∈ Icc (-T) T, γ₁' t ∈ W := fun t ht => h1_mem (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h2_mem' : ∀ t ∈ Icc (-T) T, γ₂' t ∈ W := fun t ht => h2_mem (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1_ode' : ∀ t ∈ Icc (-T) T, HasDerivAt γ₁' (-V (γ₁' t)) t := by
      intro t ht
      have h := (h1_ode (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
      simpa [γ₁', Function.comp_def] using h
    have h2_ode' : ∀ t ∈ Icc (-T) T, HasDerivAt γ₂' (-V (γ₂' t)) t := by
      intro t ht
      have h := (h2_ode (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)
      simpa [γ₂', Function.comp_def] using h
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {s ∈ Icc 0 T | γ₁' s ≠ γ₂' s}
    have hSne : S.Nonempty := by
      rcases hnot with ⟨t, ht, hne⟩
      exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa [γ₁', γ₂'] using hne⟩
    have hSbd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
    set t₀ := sInf S
    have ht₀_mem : t₀ ∈ Icc 0 T := by
      refine ⟨le_csInf hSne (fun s hs => hs.1.1), ?_⟩
      rcases hSne with ⟨s, hs⟩
      exact (csInf_le hSbd hs).trans hs.1.2
    have ht₀_eq : γ₁' t₀ = γ₂' t₀ := by
      by_cases ht0 : t₀ = 0
      · rw [ht0]; simpa [γ₁', γ₂'] using h0
      · have ht0_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 (Ne.symm ht0)
        have h_left : ∀ s ∈ Ico 0 t₀, γ₁' s = γ₂' s := by
          intro s hs; by_contra hne
          exact not_lt_of_ge (csInf_le hSbd ⟨⟨hs.1, le_trans hs.2.le ht₀_mem.2⟩, hne⟩) hs.2
        have hlim1 : Tendsto γ₁' (𝓝[<] t₀) (nhds (γ₁' t₀)) :=
          (h1_ode' t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto γ₂' (𝓝[<] t₀) (nhds (γ₂' t₀)) :=
          (h2_ode' t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hlim1.congr' (by filter_upwards [Ioo_mem_nhdsLT ht0_pos] with s hs; exact h_left s ⟨hs.1.le, hs.2⟩)) hlim2
    have hball1 : ∀ᶠ s in 𝓝 t₀, dist (γ₁' s) (γ₁' t₀) < r := by
      have hc : ContinuousAt (fun s => dist (γ₁' s) (γ₁' t₀)) t₀ :=
        (h1_ode' t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.dist continuousAt_const
      exact hc.eventually (by dsimp only; rw [dist_self]; exact gt_mem_nhds hr)
    have hball2 : ∀ᶠ s in 𝓝 t₀, dist (γ₂' s) (γ₁' t₀) < r := by
      have hc : ContinuousAt (fun s => dist (γ₂' s) (γ₁' t₀)) t₀ :=
        (h2_ode' t₀ ⟨by linarith [ht₀_mem.1], ht₀_mem.2⟩).continuousAt.dist continuousAt_const
      exact hc.eventually (by dsimp only; rw [← ht₀_eq, dist_self]; exact gt_mem_nhds hr)
    obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff.mp (hball1.and hball2)
    have h_eq_loc : ∀ s ∈ Icc t₀ (min T (t₀ + δ / 2)), γ₁' s = γ₂' s := by
      have hsub_Icc : Icc t₀ (min T (t₀ + δ / 2)) ⊆ Icc (-T) T :=
        fun s hs => ⟨by linarith [hs.1, ht₀_mem.1], le_trans hs.2 (min_le_left _ _)⟩
      have hc1 : ContinuousOn γ₁' (Icc t₀ (min T (t₀ + δ / 2))) :=
        fun s hs => (h1_ode' s (hsub_Icc hs)).continuousAt.continuousWithinAt
      have hc2 : ContinuousOn γ₂' (Icc t₀ (min T (t₀ + δ / 2))) :=
        fun s hs => (h2_ode' s (hsub_Icc hs)).continuousAt.continuousWithinAt
      have hdiff_zero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := (L : ℝ))
        (a := t₀) (b := min T (t₀ + δ / 2))
        (f := fun s => γ₁' s - γ₂' s) (f' := fun s => -V (γ₁' s) - (-V (γ₂' s)))
        (hc1.sub hc2)
        (fun s hs => ((h1_ode' s (hsub_Icc (Ico_subset_Icc_self hs))).sub
          (h2_ode' s (hsub_Icc (Ico_subset_Icc_self hs)))).hasDerivWithinAt)
        (sub_eq_zero.mpr ht₀_eq)
        (fun s hs => by
          have hs_close : dist s t₀ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
            have := lt_of_lt_of_le hs.2 (min_le_right _ _)
            linarith
          have ⟨hb1, hb2⟩ := hboth hs_close
          have hK0 : γ₁' t₀ ∈ K := Or.inl ⟨-t₀, ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.1]⟩, rfl⟩
          have hLip0 := (hLip (γ₁' t₀) hK0).dist_le_mul (γ₁' s) (mem_closedBall.mpr hb1.le)
            (γ₂' s) (mem_closedBall.mpr hb2.le)
          have hneg : ‖-V (γ₁' s) - -V (γ₂' s)‖ = ‖V (γ₁' s) - V (γ₂' s)‖ := by
            rw [← norm_neg]; congr 1; abel
          rw [hneg]; simpa [dist_eq_norm] using hLip0)
      intro s hs; exact sub_eq_zero.mp (hdiff_zero s hs)
    by_cases htT : t₀ = T
    · have : ∀ s ∈ S, s = T := fun s hs => le_antisymm hs.1.2 (htT ▸ csInf_le hSbd hs)
      rcases hSne with ⟨s, hs⟩
      rw [this s hs] at hs
      exact hs.2 (htT ▸ ht₀_eq)
    · have ht₀_lt : t₀ < min T (t₀ + δ / 2) := lt_min (lt_of_le_of_ne ht₀_mem.2 htT) (by linarith)
      obtain ⟨s, hsS, hs_lt⟩ := Real.lt_sInf_add_pos hSne (sub_pos.mpr ht₀_lt)
      exact hsS.2 (h_eq_loc s ⟨csInf_le hSbd hsS, by linarith⟩)
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact h_pos t ⟨ht0, ht.2⟩
  · exact h_neg t ⟨ht.1, le_of_not_ge ht0⟩

/-! ### 3. Local existence & extension of flows along compact sets -/

/-- Local Picard-Lindelöf uniform step on a compact subset `K ⊆ W` of a `C^1` vector field:
there exist `δ_space > 0` and `τ > 0` such that every `x` within `δ_space` of `K` has a
unique trajectory on `[-τ, τ]` staying in `W`. -/
lemma exists_uniform_short_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} {W K : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ p ∈ K, ∀ x ∈ closedBall p r, ∃ γ : ℝ → E,
        γ 0 = x ∧
        (∀ t ∈ Icc (-τ) τ, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t) := by
  have hloc : ∀ p ∈ K, ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ x ∈ closedBall p (2 * r), ∃ γ : ℝ → E,
        γ 0 = x ∧ ∀ t ∈ Icc (-τ) τ, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t := by
    intro p hp
    have hV_at : ContDiffAt ℝ 1 V p := (hV p (hKW hp)).contDiffAt (hW.mem_nhds (hKW hp))
    obtain ⟨r₀, hr₀, ε, hε, hpl⟩ := ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt hV_at 0
    -- Shrink r₀ and ε so that the trajectory stays inside a ball contained in W!
    obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hW p (hKW hp)
    have hVcont : ContinuousAt V p := hV_at.continuousAt
    obtain ⟨ρ', hρ', hVbd⟩ := Metric.continuousAt_iff.mp hVcont 1 zero_lt_one
    let R : ℝ := min (ρ / 2) (min (ρ' / 2) r₀)
    have hR : 0 < R := lt_min (by linarith) (lt_min (by linarith) hr₀)
    let M : ℝ := ‖V p‖ + 1
    have hM : 0 < M := by positivity
    let τ : ℝ := min (ε / 2) (R / (4 * M))
    have hτ : 0 < τ := lt_min (by linarith) (by positivity)
    refine ⟨R / 4, by linarith, τ, hτ, fun x hx => ?_⟩
    have hx_r₀ : x ∈ closedBall p r₀ := by
      have h1 : dist x p ≤ 2 * (R / 4) := mem_closedBall.mp hx
      have h2 : R ≤ r₀ := le_trans (min_le_right _ _) (min_le_right _ _)
      exact mem_closedBall.mpr (by linarith)
    obtain ⟨γ, hγ0, hγ_ode⟩ := hpl x hx_r₀
    refine ⟨γ, hγ0, fun t ht => ?_⟩
    have ht_Ioo : t ∈ Ioo (0 - ε) (0 + ε) := by
      have hτ_le : τ ≤ ε / 2 := min_le_left _ _
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨?_, hγ_ode t ht_Ioo⟩
    -- Prove γ t ∈ ball p ρ ⊆ W by showing dist (γ s) p < R for all s ∈ [-τ, τ]!
    have hstay : ∀ s ∈ Icc (-τ) τ, dist (γ s) p < R := by
      by_contra hnot
      push Not at hnot
      -- First exit time from ball p R on [0, τ] or [-τ, 0]
      have h_exit : ∃ s ∈ Icc (-τ) τ, dist (γ s) p = R ∧
          ∀ u, |u| ≤ |s| → dist (γ u) p ≤ R := by
        let A : Set ℝ := {a ∈ Icc 0 τ | R ≤ dist (γ a) p ∨ R ≤ dist (γ (-a)) p}
        have hAne : A.Nonempty := by
          rcases hnot with ⟨s, hs, hge⟩
          refine ⟨|s|, ⟨abs_nonneg s, abs_le.mpr hs⟩, ?_⟩
          by_cases hs0 : 0 ≤ s
          · left; rwa [abs_of_nonneg hs0]
          · right; rw [abs_of_neg (lt_of_not_ge hs0), neg_neg]; exact hge
        have hAbd : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
        set a₀ := sInf A
        have ha₀_mem : a₀ ∈ Icc 0 τ :=
          ⟨le_csInf hAne (fun a ha => ha.1.1),
           let ⟨a, ha⟩ := hAne; (csInf_le hAbd ha).trans ha.1.2⟩
        have hcont_pos : ContinuousOn (fun a => dist (γ a) p) (Icc 0 τ) := by
          intro a ha
          have ha_Ioo : a ∈ Ioo (0 - ε) (0 + ε) := by
            have := min_le_left (ε / 2) (R / (4 * M)); exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
          exact ContinuousAt.continuousWithinAt ((hγ_ode a ha_Ioo).continuousAt.dist continuousAt_const)
        have hcont_neg : ContinuousOn (fun a => dist (γ (-a)) p) (Icc 0 τ) := by
          intro a ha
          have ha_Ioo : -a ∈ Ioo (0 - ε) (0 + ε) := by
            have := min_le_left (ε / 2) (R / (4 * M)); exact ⟨by linarith [ha.2], by linarith [ha.1]⟩
          exact ContinuousAt.continuousWithinAt
            (((hγ_ode (-a) ha_Ioo).continuousAt.comp continuous_neg.continuousAt).dist continuousAt_const)
        have hA_mem : a₀ ∈ A := by
          have hcl : a₀ ∈ closure A := csInf_mem_closure hAne hAbd
          have hc1 : IsClosed (Icc 0 τ ∩ (fun a => dist (γ a) p) ⁻¹' Ici R) :=
            hcont_pos.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have hc2 : IsClosed (Icc 0 τ ∩ (fun a => dist (γ (-a)) p) ⁻¹' Ici R) :=
            hcont_neg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have hAeq : A = (Icc 0 τ ∩ (fun a => dist (γ a) p) ⁻¹' Ici R) ∪
              (Icc 0 τ ∩ (fun a => dist (γ (-a)) p) ⁻¹' Ici R) := by
            ext a; simp only [A, mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ici]; tauto
          rw [hAeq] at hcl ⊢
          rwa [(hc1.union hc2).closure_eq] at hcl
        have ha₀_pos : 0 < a₀ := by
          by_contra h0
          have ha0 : a₀ = 0 := le_antisymm (le_of_not_gt h0) ha₀_mem.1
          rw [ha0] at hA_mem
          have hdist0 : dist (γ 0) p ≤ R / 2 := by
            rw [hγ0]; have := mem_closedBall.mp hx; linarith
          rcases hA_mem.2 with h1 | h1
          · linarith
          · rw [neg_zero] at h1; linarith
        have hle_R : ∀ u, |u| ≤ a₀ → dist (γ u) p ≤ R := by
          intro u hu
          by_cases hlt : |u| < a₀
          · have hnotA : |u| ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) hlt
            simp only [A, mem_setOf_eq, not_and, not_or, not_le] at hnotA
            have ⟨h1, h2⟩ := hnotA ⟨abs_nonneg u, le_trans hlt.le ha₀_mem.2⟩
            by_cases hu0 : 0 ≤ u
            · rw [abs_of_nonneg hu0] at h1; exact h1.le
            · rw [abs_of_neg (lt_of_not_ge hu0), neg_neg] at h2; exact h2.le
          · have heq : |u| = a₀ := le_antisymm hu (le_of_not_gt hlt)
            -- By continuity from inside |u| < a₀!
            have hu_Ioo : u ∈ Ioo (0 - ε) (0 + ε) := by
              have := min_le_left (ε / 2) (R / (4 * M))
              have : |u| ≤ τ := heq ▸ ha₀_mem.2
              exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
            have hcont_u : ContinuousAt (fun v => dist (γ v) p) u :=
              (hγ_ode u hu_Ioo).continuousAt.dist continuousAt_const
            have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * u) atTop (nhds u) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
                refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
                simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
              have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (nhds 1) := by
                simpa using tendsto_const_nhds.sub h0
              simpa using h1.mul_const u
            refine le_of_tendsto (hcont_u.tendsto.comp htend) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
            have hfac_lt : |1 - 1 / ((n : ℝ) + 2)| < 1 := by
              rw [abs_of_nonneg (by
                have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
                linarith)]
              have : 0 < 1 / ((n : ℝ) + 2) := by positivity
              linarith
            have habs_lt : |(1 - 1 / ((n : ℝ) + 2)) * u| < a₀ := by
              rw [abs_mul, heq]; nlinarith
            have hnotA : |(1 - 1 / ((n : ℝ) + 2)) * u| ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) habs_lt
            simp only [A, mem_setOf_eq, not_and, not_or, not_le] at hnotA
            have ⟨h1, h2⟩ := hnotA ⟨abs_nonneg _, le_trans habs_lt.le ha₀_mem.2⟩
            by_cases hv : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * u
            · rw [abs_of_nonneg hv] at h1; exact h1.le
            · rw [abs_of_neg (lt_of_not_ge hv), neg_neg] at h2; exact h2.le
        rcases hA_mem.2 with hge | hge
        · refine ⟨a₀, ⟨by linarith [ha₀_mem.1], ha₀_mem.2⟩,
            le_antisymm (hle_R a₀ (by rw [abs_of_nonneg ha₀_mem.1])) hge,
            fun u hu => hle_R u (by rwa [abs_of_nonneg ha₀_mem.1] at hu)⟩
        · refine ⟨-a₀, ⟨by linarith [ha₀_mem.2], by linarith [ha₀_mem.1]⟩,
            le_antisymm (hle_R (-a₀) (by rw [abs_neg, abs_of_nonneg ha₀_mem.1])) hge,
            fun u hu => hle_R u (by rwa [abs_neg, abs_of_nonneg ha₀_mem.1] at hu)⟩
      rcases h_exit with ⟨s, hs, hdist_eq, hstay_s⟩
      -- By MVT on uIcc 0 s, ‖γ s - γ 0‖ ≤ M * |s| ≤ M * τ ≤ R / 4, so dist (γ s) p ≤ 3R/4 < R!
      have hV_bd_s : ∀ u ∈ uIcc 0 s, ‖V (γ u)‖ ≤ M := by
        intro u hu
        have hu_abs : |u| ≤ |s| := by
          rcases le_total 0 s with hs0 | hs0
          · rw [uIcc_of_le hs0] at hu
            rw [abs_of_nonneg hu.1, abs_of_nonneg hs0]; exact hu.2
          · rw [uIcc_of_ge hs0] at hu
            rw [abs_of_nonpos hu.2, abs_of_nonpos hs0]; linarith [hu.1]
        have hu_R : dist (γ u) p ≤ R := hstay_s u hu_abs
        have hu_ρ' : dist (γ u) p < ρ' := lt_of_le_of_lt hu_R (by
          have := le_trans (min_le_right (ρ / 2) _) (min_le_left (ρ' / 2) r₀); linarith)
        have hVclose := hVbd hu_ρ'
        rw [dist_eq_norm] at hVclose
        linarith [norm_sub_norm_le (V (γ u)) (V p)]
      have hmvt : ‖γ s - γ 0‖ ≤ M * |s| := by
        rcases le_total 0 s with hs0 | hs0
        · rw [abs_of_nonneg hs0]
          have hsub : Icc 0 s ⊆ Ioo (0 - ε) (0 + ε) := fun u hu => by
            have := min_le_left (ε / 2) (R / (4 * M))
            exact ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
          have hres := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun u hu => (hγ_ode u (hsub hu)).differentiableAt)
            (fun u hu => by
              rw [(hγ_ode u (hsub hu)).deriv]
              exact hV_bd_s u (by rwa [uIcc_of_le hs0]))
            (convex_Icc 0 s) (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0)
          simpa [Real.norm_eq_abs, abs_of_nonneg hs0] using hres
        · rw [abs_of_nonpos hs0]
          have hsub : Icc s 0 ⊆ Ioo (0 - ε) (0 + ε) := fun u hu => by
            have := min_le_left (ε / 2) (R / (4 * M))
            exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩
          have hres := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun u hu => (hγ_ode u (hsub hu)).differentiableAt)
            (fun u hu => by
              rw [(hγ_ode u (hsub hu)).deriv]
              exact hV_bd_s u (by rwa [uIcc_of_ge hs0]))
            (convex_Icc s 0) (right_mem_Icc.mpr hs0) (left_mem_Icc.mpr hs0)
          simpa [Real.norm_eq_abs, abs_of_nonpos hs0] using hres
      have hMτ : M * |s| ≤ R / 4 := by
        have hs_abs : |s| ≤ τ := abs_le.mpr hs
        have hτ_le : τ ≤ R / (4 * M) := min_le_right _ _
        calc M * |s| ≤ M * (R / (4 * M)) := mul_le_mul_of_nonneg_left (le_trans hs_abs hτ_le) hM.le
          _ = R / 4 := by field_simp [ne_of_gt hM]
      have hdist0 : dist (γ 0) p ≤ R / 2 := by
        rw [hγ0]; have := mem_closedBall.mp hx; linarith
      have htri : dist (γ s) p ≤ ‖γ s - γ 0‖ + dist (γ 0) p := by
        rw [← dist_eq_norm]; exact dist_triangle _ _ _
      linarith
    exact hρW (lt_trans (hstay t ht) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  -- Compactness of K gives uniform r, τ
  have hloc_all : ∀ p : E, ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ),
      p ∈ K → ∀ x ∈ closedBall p (2 * r), ∃ γ : ℝ → E,
        γ 0 = x ∧ ∀ t ∈ Icc (-τ) τ, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t := by
    intro p
    by_cases hp : p ∈ K
    · obtain ⟨r, hr, τ, hτ, hf⟩ := hloc p hp
      exact ⟨r, hr, τ, hτ, fun _ => hf⟩
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => (hp h).elim⟩
  choose r_of hr_pos τ_of hτ_pos hflow_of using hloc_all
  obtain ⟨s, hsK, hs_fin, hcov⟩ := hK.elim_finite_subcover_image
    (fun p _ => isOpen_ball (x := p) (ε := r_of p))
    (fun p hp => mem_biUnion hp (mem_ball_self (hr_pos p)))
  let sf : Finset E := hs_fin.toFinset
  by_cases hKne : K.Nonempty
  · have hs_ne : sf.Nonempty := by
      rcases hKne with ⟨p₀, hp₀⟩
      rcases mem_iUnion₂.mp (hcov hp₀) with ⟨q, hq, _⟩
      exact ⟨q, hs_fin.mem_toFinset.mpr hq⟩
    let r : ℝ := sf.inf' hs_ne (fun q => r_of q)
    let τ : ℝ := sf.inf' hs_ne (fun q => τ_of q)
    refine ⟨r, (Finset.lt_inf'_iff hs_ne).mpr fun q _ => hr_pos q,
            τ, (Finset.lt_inf'_iff hs_ne).mpr fun q _ => hτ_pos q,
            fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hcov hp) with ⟨q, hqs, hpq⟩
    have hrq : r ≤ r_of q := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hqs)
    have hτq : τ ≤ τ_of q := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hqs)
    have hxq : x ∈ closedBall q (2 * r_of q) := by
      rw [mem_closedBall] at hx ⊢
      have hpq' : dist p q < r_of q := mem_ball.mp hpq
      linarith [dist_triangle x p q]
    obtain ⟨γ, hγ0, hγ_ode⟩ := hflow_of q (hsK hqs) x hxq
    exact ⟨γ, hγ0, fun t ht => hγ_ode t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun _ h => h.elim⟩

/-! ### 4. Flow extension along compact sets and local Lipschitz continuity -/

/-- Auxiliary: if `Φ t x` and `Φ t x₀` both solve `γ' = V(γ)` on `[-T, T]` inside `W`,
with `V` `L`-Lipschitz on `closedBall (Φ t x₀) r` for all `t ∈ [-T, T]`, and
`‖x - x₀‖ * exp (L * T) < r`, then `‖Φ t x - Φ t x₀‖ ≤ exp (L * |t|) * ‖x - x₀‖` on `[-T, T]`. -/
lemma ode_dist_le_exp_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {T r L : ℝ} (hT : 0 ≤ T) (hr : 0 < r) (hL : 0 ≤ L)
    {γ₁ γ₂ : ℝ → E}
    (h1_ode : ∀ t ∈ Icc (-T) T, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc (-T) T, HasDerivAt γ₂ (V (γ₂ t)) t)
    (hLip : ∀ t ∈ Icc (-T) T, ∀ y ∈ closedBall (γ₂ t) r,
      ‖V y - V (γ₂ t)‖ ≤ L * ‖y - γ₂ t‖)
    (hinit : ‖γ₁ 0 - γ₂ 0‖ * Real.exp (L * T) < r) :
    ∀ t ∈ Icc (-T) T, ‖γ₁ t - γ₂ t‖ ≤ Real.exp (L * |t|) * ‖γ₁ 0 - γ₂ 0‖ := by
  have h1_cont : ContinuousOn γ₁ (Icc (-T) T) := fun t ht => (h1_ode t ht).continuousAt.continuousWithinAt
  have h2_cont : ContinuousOn γ₂ (Icc (-T) T) := fun t ht => (h2_ode t ht).continuousAt.continuousWithinAt
  have hstay : ∀ t ∈ Icc (-T) T, ‖γ₁ t - γ₂ t‖ < r := by
    by_contra hnot
    push Not at hnot
    let A : Set ℝ := {a ∈ Icc 0 T | r ≤ ‖γ₁ a - γ₂ a‖ ∨ r ≤ ‖γ₁ (-a) - γ₂ (-a)‖}
    have hAne : A.Nonempty := by
      rcases hnot with ⟨t, ht, hge⟩
      refine ⟨|t|, ⟨abs_nonneg t, abs_le.mpr ht⟩, ?_⟩
      by_cases ht0 : 0 ≤ t
      · left; rwa [abs_of_nonneg ht0]
      · right; rw [abs_of_neg (lt_of_not_ge ht0), neg_neg]; exact hge
    have hAbd : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
    set a₀ := sInf A
    have ha₀_mem : a₀ ∈ Icc 0 T :=
      ⟨le_csInf hAne (fun a ha => ha.1.1),
       let ⟨a, ha⟩ := hAne; (csInf_le hAbd ha).trans ha.1.2⟩
    have hcont_pos : ContinuousOn (fun a => ‖γ₁ a - γ₂ a‖) (Icc 0 T) :=
      ((h1_cont.mono fun a (ha : a ∈ Icc 0 T) => ⟨by linarith [ha.1], ha.2⟩).sub
        (h2_cont.mono fun a (ha : a ∈ Icc 0 T) => ⟨by linarith [ha.1], ha.2⟩)).norm
    have hcont_neg : ContinuousOn (fun a => ‖γ₁ (-a) - γ₂ (-a)‖) (Icc 0 T) := by
      have hsub : MapsTo Neg.neg (Icc 0 T) (Icc (-T) T) := fun a ha => ⟨by linarith [ha.2], by linarith [ha.1]⟩
      exact ((h1_cont.comp continuous_neg.continuousOn hsub).sub
        (h2_cont.comp continuous_neg.continuousOn hsub)).norm
    have hA_mem : a₀ ∈ A := by
      have hcl : a₀ ∈ closure A := csInf_mem_closure hAne hAbd
      have hc1 : IsClosed (Icc 0 T ∩ (fun a => ‖γ₁ a - γ₂ a‖) ⁻¹' Ici r) :=
        hcont_pos.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hc2 : IsClosed (Icc 0 T ∩ (fun a => ‖γ₁ (-a) - γ₂ (-a)‖) ⁻¹' Ici r) :=
        hcont_neg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hAeq : A = (Icc 0 T ∩ (fun a => ‖γ₁ a - γ₂ a‖) ⁻¹' Ici r) ∪
          (Icc 0 T ∩ (fun a => ‖γ₁ (-a) - γ₂ (-a)‖) ⁻¹' Ici r) := by
        ext a; simp only [A, mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage, mem_Ici]; tauto
      rw [hAeq] at hcl ⊢
      rwa [(hc1.union hc2).closure_eq] at hcl
    have h0_lt : ‖γ₁ 0 - γ₂ 0‖ < r := by
      have h1 : (1 : ℝ) ≤ Real.exp (L * T) := Real.one_le_exp (mul_nonneg hL hT)
      nlinarith [norm_nonneg (γ₁ 0 - γ₂ 0)]
    have ha₀_pos : 0 < a₀ := by
      by_contra h0
      have ha0 : a₀ = 0 := le_antisymm (le_of_not_gt h0) ha₀_mem.1
      rw [ha0] at hA_mem
      rcases hA_mem.2 with h1 | h1
      · linarith
      · rw [neg_zero] at h1; linarith
    have hle_r : ∀ u ∈ Icc (-a₀) a₀, ‖γ₁ u - γ₂ u‖ ≤ r := by
      intro u hu
      have hu_sub : Icc (-a₀) a₀ ⊆ Icc (-T) T := fun v hv =>
        ⟨by linarith [hv.1, ha₀_mem.2], le_trans hv.2 ha₀_mem.2⟩
      by_cases hlt : |u| < a₀
      · have hnotA : |u| ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) hlt
        simp only [A, mem_setOf_eq, not_and, not_or, not_le] at hnotA
        have ⟨h1, h2⟩ := hnotA ⟨abs_nonneg u, le_trans hlt.le ha₀_mem.2⟩
        by_cases hu0 : 0 ≤ u
        · rw [abs_of_nonneg hu0] at h1; exact h1.le
        · rw [abs_of_neg (lt_of_not_ge hu0), neg_neg] at h2; exact h2.le
      · have heq : |u| = a₀ := le_antisymm (abs_le.mpr hu) (le_of_not_gt hlt)
        have hcont_u : ContinuousAt (fun v => ‖γ₁ v - γ₂ v‖) u :=
          ((h1_ode u (hu_sub hu)).continuousAt.sub (h2_ode u (hu_sub hu)).continuousAt).norm
        have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * u) atTop (nhds u) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
            refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
            simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const u
        refine le_of_tendsto (hcont_u.tendsto.comp htend) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        have hfac_lt : |1 - 1 / ((n : ℝ) + 2)| < 1 := by
          have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos2]; linarith
          have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
          rw [abs_of_nonneg (by linarith)]; linarith
        have habs_lt : |(1 - 1 / ((n : ℝ) + 2)) * u| < a₀ := by rw [abs_mul, heq]; nlinarith
        have hnotA : |(1 - 1 / ((n : ℝ) + 2)) * u| ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) habs_lt
        simp only [A, mem_setOf_eq, not_and, not_or, not_le] at hnotA
        have ⟨h1, h2⟩ := hnotA ⟨abs_nonneg _, le_trans habs_lt.le ha₀_mem.2⟩
        by_cases hv : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * u
        · rw [abs_of_nonneg hv] at h1; exact h1.le
        · rw [abs_of_neg (lt_of_not_ge hv), neg_neg] at h2; exact h2.le
    -- Apply norm_le_gronwall_abs on [-a₀, a₀]
    have hsub_a₀ : Icc (-a₀) a₀ ⊆ Icc (-T) T := fun v hv =>
      ⟨by linarith [hv.1, ha₀_mem.2], le_trans hv.2 ha₀_mem.2⟩
    have hgron := norm_le_gronwall_abs ha₀_mem.1
      ((h1_cont.mono hsub_a₀).sub (h2_cont.mono hsub_a₀))
      (fun t ht => (h1_ode t (hsub_a₀ ht)).sub (h2_ode t (hsub_a₀ ht)))
      (le_refl _)
      (fun t ht => by
        rw [add_zero]
        exact hLip t (hsub_a₀ ht) (γ₁ t) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle_r t ht)))
    have hbd_a₀ : ∀ s ∈ Icc (-a₀) a₀, ‖γ₁ s - γ₂ s‖ < r := fun s hs => by
      have h1 := hgron s hs
      simp only [Pi.sub_apply, gronwallBound_ε0] at h1
      have h2 : Real.exp (L * |s|) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_trans (abs_le.mpr hs) ha₀_mem.2) hL)
      have h3 : ‖γ₁ 0 - γ₂ 0‖ * Real.exp (L * |s|) ≤ ‖γ₁ 0 - γ₂ 0‖ * Real.exp (L * T) :=
        mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      linarith
    rcases hA_mem.2 with hge | hge
    · linarith [hbd_a₀ a₀ ⟨by linarith [ha₀_mem.1], le_rfl⟩]
    · linarith [hbd_a₀ (-a₀) ⟨le_rfl, by linarith [ha₀_mem.1]⟩]
  -- Now hstay holds on all of [-T, T], so apply norm_le_gronwall_abs directly!
  have hgron := norm_le_gronwall_abs hT (h1_cont.sub h2_cont)
    (fun t ht => (h1_ode t ht).sub (h2_ode t ht))
    (le_refl _)
    (fun t ht => by
      rw [add_zero]
      exact hLip t ht (γ₁ t) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hstay t ht).le)))
  intro t ht
  have h1 := hgron t ht
  rw [gronwallBound_ε0, mul_comm] at h1
  exact h1

/-- Local existence of an ODE flow on `[-T, T] × U` around a compact set `K ⊆ W` whose points
have trajectories on `[-T, T]` staying in `W`. -/
theorem exists_flow_on_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} {W K : Set E} (hW : IsOpen W) (hV : ContDiffOn ℝ 1 V W)
    (hK : IsCompact K) (hKW : K ⊆ W) {T : ℝ} (hT : 0 ≤ T)
    (hK_traj : ∀ p ∈ K, ∃ γ : ℝ → E, γ 0 = p ∧
      ∀ t ∈ Icc (-T) T, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t) :
    ∃ U : Set E, ∃ Φ : ℝ → E → E,
      IsOpen U ∧ K ⊆ U ∧ U ⊆ W ∧
      (∀ x ∈ U, Φ 0 x = x) ∧
      (∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) := by
  -- For each p ∈ K, construct δ_p > 0 such that every x ∈ ball p δ_p has a trajectory on [-T, T] in W!
  have hpt : ∀ p ∈ K, ∃ δ > (0 : ℝ), ball p δ ⊆ W ∧
      ∀ x ∈ ball p δ, ∃ γ : ℝ → E, γ 0 = x ∧
        ∀ t ∈ Icc (-T) T, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t := by
    intro p hp
    obtain ⟨γ₀, hγ₀0, hγ₀_ode⟩ := hK_traj p hp
    have hγ₀_cont : ContinuousOn γ₀ (Icc (-T) T) :=
      fun t ht => (hγ₀_ode t ht).2.continuousAt.continuousWithinAt
    let Γ : Set E := γ₀ '' Icc (-T) T
    have hΓ_comp : IsCompact Γ := isCompact_Icc.image_of_continuousOn hγ₀_cont
    have hΓW : Γ ⊆ W := Set.image_subset_iff.mpr fun t ht => (hγ₀_ode t ht).1
    obtain ⟨r₁, hr₁, L, hr₁W, hLip⟩ := lipschitzOnWith_of_contDiffOn_one_compact hW hV hΓ_comp hΓW
    obtain ⟨r₂, hr₂, τ, hτ, hshort⟩ := exists_uniform_short_flow hW hV hΓ_comp hΓW
    -- Choose N ≥ 1 with h := T / N ≤ τ / 2
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * T / τ)
    let M : ℕ := max N 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    let h : ℝ := T / (M : ℝ)
    have hh_nonneg : 0 ≤ h := div_nonneg hT hM_pos.le
    have hh_le_τ : h ≤ τ / 2 := by
      have h1 : 2 * T / τ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
      have h2 : 2 * T < (M : ℝ) * τ := (div_lt_iff₀ hτ).mp h1
      rw [div_le_iff₀ hM_pos]
      linarith
    let r_safe : ℝ := min r₁ r₂
    have hr_safe : 0 < r_safe := lt_min hr₁ hr₂
    let δ : ℝ := r_safe / (2 * Real.exp ((L : ℝ) * T))
    have hδ : 0 < δ := by positivity
    -- Helper: extend forward on [0, k * h] for any k ≤ M, and backward symmetrically!
    have h_fwd : ∀ (V' : E → E) (γ' : ℝ → E),
        (ContDiffOn ℝ 1 V' W) →
        (∀ t ∈ Icc (-T) T, γ' t ∈ W ∧ HasDerivAt γ' (V' (γ' t)) t) →
        (∀ t ∈ Icc (-T) T, closedBall (γ' t) r₁ ⊆ W ∧ LipschitzOnWith L V' (closedBall (γ' t) r₁)) →
        (∀ t ∈ Icc (-T) T, ∀ x ∈ closedBall (γ' t) r₂, ∃ η : ℝ → E,
          η 0 = x ∧ ∀ s ∈ Icc (-τ) τ, η s ∈ W ∧ HasDerivAt η (V' (η s)) s) →
        ∀ x ∈ ball (γ' 0) δ, ∀ k : ℕ, k ≤ M →
          ∃ η : ℝ → E, η 0 = x ∧
            (∀ t ∈ Icc (-τ) ((k : ℝ) * h + τ / 2), η t ∈ W ∧ HasDerivAt η (V' (η t)) t) ∧
            ‖η ((k : ℝ) * h) - γ' ((k : ℝ) * h)‖ ≤ Real.exp ((L : ℝ) * ((k : ℝ) * h)) * ‖x - γ' 0‖ := by
      intro V' γ' hV' hγ' hLip' hshort' x hx k
      induction k with
      | zero =>
        intro _
        have hx_r₂ : x ∈ closedBall (γ' 0) r₂ := by
          rw [mem_closedBall]
          have h1 : dist x (γ' 0) < δ := mem_ball.mp hx
          have h2 : (1 : ℝ) ≤ Real.exp ((L : ℝ) * T) := Real.one_le_exp (mul_nonneg L.coe_nonneg hT)
          have h3 : δ ≤ r_safe / 2 := by
            dsimp only [δ]
            exact div_le_div_of_nonneg_left hr_safe.le (by positivity) (by linarith)
          have h4 : r_safe ≤ r₂ := min_le_right _ _
          linarith
        obtain ⟨η, hη0, hη_ode⟩ := hshort' 0 ⟨by linarith, hT⟩ x hx_r₂
        refine ⟨η, hη0, fun t ht => hη_ode t ⟨ht.1, by linarith [ht.2]⟩, ?_⟩
        simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, one_mul, hη0, le_refl]
      | succ k ih =>
        intro hkM
        obtain ⟨η₁, hη₁0, hη₁_ode, hη₁_dist⟩ := ih (Nat.le_of_succ_le hkM)
        set t_k : ℝ := (k : ℝ) * h
        have ht_k_mem : t_k ∈ Icc (-T) T := by
          have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.le_of_succ_le hkM
          have hkh_le : t_k ≤ T := by
            dsimp only [t_k, h]
            calc (k : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
                  mul_le_mul_of_nonneg_right hk_le (div_nonneg hT hM_pos.le)
              _ = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
          exact ⟨by have : 0 ≤ t_k := mul_nonneg (Nat.cast_nonneg k) hh_nonneg; linarith, hkh_le⟩
        have ht_k_nonneg : 0 ≤ t_k := mul_nonneg (Nat.cast_nonneg k) hh_nonneg
        have hdist_lt_r : ‖η₁ t_k - γ' t_k‖ < r_safe / 2 := by
          have hx_lt : ‖x - γ' 0‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hx
          have hexp : Real.exp ((L : ℝ) * t_k) ≤ Real.exp ((L : ℝ) * T) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_k_mem.2 L.coe_nonneg)
          calc ‖η₁ t_k - γ' t_k‖ ≤ Real.exp ((L : ℝ) * t_k) * ‖x - γ' 0‖ := hη₁_dist
            _ ≤ Real.exp ((L : ℝ) * T) * ‖x - γ' 0‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
            _ < Real.exp ((L : ℝ) * T) * δ := mul_lt_mul_of_pos_left hx_lt (Real.exp_pos _)
            _ = r_safe / 2 := by dsimp only [δ]; field_simp
        have hmem_r₂ : η₁ t_k ∈ closedBall (γ' t_k) r₂ := by
          rw [mem_closedBall, dist_eq_norm]
          have : r_safe ≤ r₂ := min_le_right _ _
          linarith
        obtain ⟨η₂, hη₂0, hη₂_ode⟩ := hshort' t_k ht_k_mem (η₁ t_k) hmem_r₂
        -- On [t_k - τ/2, t_k + τ/2], η₁(t) and η₂(t - t_k) BOTH solve V' with same value at t_k!
        -- So they AGREE on [t_k - τ/2, t_k + τ/2]!
        have h_agree : ∀ s ∈ Icc (-(τ / 2)) (τ / 2), η₁ (t_k + s) = η₂ s := by
          refine ode_unique_Icc hW hV' (by linarith : 0 ≤ τ / 2)
            (fun s hs => (hη₁_ode (t_k + s) ⟨by linarith [hs.1, ht_k_nonneg], by linarith [hs.2]⟩).1)
            (fun s hs => (hη₂_ode s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1)
            (fun s hs => by
              have h1 := (hη₁_ode (t_k + s) ⟨by linarith [hs.1, ht_k_nonneg], by linarith [hs.2]⟩).2
              simpa [Function.comp_def] using h1.scomp s ((hasDerivAt_id s).const_add t_k))
            (fun s hs => (hη₂_ode s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2)
            (by simp [hη₂0])
        let η : ℝ → E := fun t => if t ≤ t_k then η₁ t else η₂ (t - t_k)
        have hη_eq1 : ∀ t ∈ Icc (-τ) (t_k + τ / 2), η t = η₁ t := by
          intro t ht
          dsimp only [η]
          split_ifs with hle
          · rfl
          · have hs : t - t_k ∈ Icc (-(τ / 2)) (τ / 2) := ⟨by linarith, by linarith [ht.2]⟩
            have := h_agree (t - t_k) hs
            simpa [add_sub_cancel] using this.symm
        have hη_eq2 : ∀ t ∈ Icc (t_k - τ / 2) (t_k + τ), η t = η₂ (t - t_k) := by
          intro t ht
          dsimp only [η]
          split_ifs with hle
          · have hs : t - t_k ∈ Icc (-(τ / 2)) (τ / 2) := ⟨by linarith [ht.1], by linarith⟩
            have := h_agree (t - t_k) hs
            simpa [add_sub_cancel] using this
          · rfl
        have hη0 : η 0 = x := by
          rw [hη_eq1 0 ⟨by linarith, by linarith [ht_k_nonneg]⟩, hη₁0]
        have hη_ode : ∀ t ∈ Icc (-τ) (((k + 1 : ℕ) : ℝ) * h + τ / 2),
            η t ∈ W ∧ HasDerivAt η (V' (η t)) t := by
          intro t ht
          have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
          rw [htk1] at ht
          by_cases hlt : t < t_k + τ / 4
          · have ht1 : t ∈ Icc (-τ) (t_k + τ / 2) := ⟨ht.1, by linarith⟩
            have h1 := hη₁_ode t ht1
            rw [hη_eq1 t ht1]
            refine ⟨h1.1, h1.2.congr_of_eventuallyEq ?_⟩
            by_cases hbot : -τ < t
            · filter_upwards [Ioo_mem_nhds hbot (by linarith : t < t_k + τ / 2)] with u hu
              exact hη_eq1 u ⟨hu.1.le, hu.2.le⟩
            · -- t = -τ: note η u = η₁ u for ALL u ≤ t_k, which is a neighborhood of -τ!
              filter_upwards [Iio_mem_nhds (by linarith [ht_k_nonneg] : t < t_k)] with u hu
              simp only [η, if_pos hu.le]
          · push Not at hlt
            have ht2 : t ∈ Icc (t_k - τ / 2) (t_k + τ) := ⟨by linarith, by linarith [ht.2, hh_le_τ]⟩
            have h2 := hη₂_ode (t - t_k) ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
            rw [hη_eq2 t ht2]
            refine ⟨h2.1, ?_⟩
            have hcomp : HasDerivAt (fun u => η₂ (u - t_k)) (V' (η₂ (t - t_k))) t := by
              simpa [Function.comp_def] using h2.2.scomp t ((hasDerivAt_id t).sub_const t_k)
            refine hcomp.congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds (by linarith : t_k < t)] with u hu
            simp only [η, if_neg (not_le_of_gt hu)]
        -- Distance bound at (k + 1) * h using ode_dist_le_exp_mul on [-h, h] shifted by t_k (or [0, h] on [0, (k+1)*h])!
        have htk1_le : ((k + 1 : ℕ) : ℝ) * h ≤ T := by
          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
          calc ((k + 1 : ℕ) : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) :=
                mul_le_mul_of_nonneg_right hk1 (div_nonneg hT hM_pos.le)
            _ = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
        -- Apply ode_dist_le_exp_mul to s ↦ η(t_k + s) and s ↦ γ'(t_k + s) on [0, h] (using [-h, h] intersected? Wait: t_k - h might be < -T only if k = 0, so just apply on [-0, ...] -> no, use [0, (k+1)*h] by mirroring or use s ∈ [-h', h'] centered at t_k + h/2? No! Just apply ode_dist_le_exp_mul to γ₁(s) = η(s), γ₂(s) = γ'(s) on [0, t_{k+1}] — wait we only have η on [-τ, t_{k+1} + τ/2]!)
        -- Even simpler: center at 0 on [0, t_{k+1}]? No, just use s ↦ η(t_k + s) on [0, h] directly via norm_le_gronwallBound!
        have hstep_dist : ‖η (((k + 1 : ℕ) : ℝ) * h) - γ' (((k + 1 : ℕ) : ℝ) * h)‖ ≤
            Real.exp ((L : ℝ) * (((k + 1 : ℕ) : ℝ) * h)) * ‖x - γ' 0‖ := by
          -- On [0, h], t_k + s ∈ [t_k, t_k + h] ⊆ [0, T] ⊆ [-T, T]!
          have hmem_s : ∀ s ∈ Icc 0 h, t_k + s ∈ Icc (-T) T := fun s hs => by
            have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
            exact ⟨by linarith [hs.1, ht_k_nonneg], by linarith [hs.2, htk1_le, htk1]⟩
          have hode_s : ∀ s ∈ Icc 0 h,
              HasDerivAt (fun u => η (t_k + u)) (V' (η (t_k + s))) s ∧
              HasDerivAt (fun u => γ' (t_k + u)) (V' (γ' (t_k + s))) s := by
            intro s hs
            have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
            have h1 := (hη_ode (t_k + s) ⟨by linarith [hs.1, ht_k_nonneg], by linarith [hs.2, htk1]⟩).2
            have h2 := (hγ' (t_k + s) (hmem_s s hs)).2
            exact ⟨by simpa [Function.comp_def] using h1.scomp s ((hasDerivAt_id s).const_add t_k),
                   by simpa [Function.comp_def] using h2.scomp s ((hasDerivAt_id s).const_add t_k)⟩
          -- Check ‖η(t_k + s) - γ'(t_k + s)‖ < r₁ for all s ∈ [0, h]
          have hstay_s : ∀ s ∈ Icc 0 h, ‖η (t_k + s) - γ' (t_k + s)‖ < r₁ := by
            by_contra hnot
            push Not at hnot
            let B : Set ℝ := {s ∈ Icc 0 h | r₁ ≤ ‖η (t_k + s) - γ' (t_k + s)‖}
            have hBne : B.Nonempty := by rcases hnot with ⟨s, hs, hge⟩; exact ⟨s, hs, hge⟩
            have hBbd : BddBelow B := ⟨0, fun s hs => hs.1.1⟩
            set s₀ := sInf B
            have hs₀_mem : s₀ ∈ Icc 0 h :=
              ⟨le_csInf hBne (fun s hs => hs.1.1), let ⟨s, hs⟩ := hBne; (csInf_le hBbd hs).trans hs.1.2⟩
            have hcont_B : ContinuousOn (fun s => ‖η (t_k + s) - γ' (t_k + s)‖) (Icc 0 h) :=
              fun s hs => ((hode_s s hs).1.continuousAt.sub (hode_s s hs).2.continuousAt).norm.continuousWithinAt
            have hB_mem : s₀ ∈ B := by
              have hcl := csInf_mem_closure hBne hBbd
              have hc : IsClosed (Icc 0 h ∩ (fun s => ‖η (t_k + s) - γ' (t_k + s)‖) ⁻¹' Ici r₁) :=
                hcont_B.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
              have hBeq : B = Icc 0 h ∩ (fun s => ‖η (t_k + s) - γ' (t_k + s)‖) ⁻¹' Ici r₁ := by
                ext s; simp [B]
              rw [hBeq] at hcl ⊢
              rwa [hc.closure_eq] at hcl
            have h0_lt : ‖η (t_k + 0) - γ' (t_k + 0)‖ < r₁ := by
              rw [add_zero, hη_eq1 t_k ⟨by linarith [ht_k_nonneg], by linarith⟩]
              have : r_safe ≤ r₁ := min_le_left _ _
              linarith
            have hle_r₁ : ∀ s ∈ Ico 0 s₀, ‖η (t_k + s) - γ' (t_k + s)‖ ≤ r₁ := fun s hs => by
              have hnotB : s ∉ B := fun h => not_lt_of_ge (csInf_le hBbd h) hs.2
              simp only [B, mem_setOf_eq, not_and, not_le] at hnotB
              exact (hnotB ⟨hs.1, le_trans hs.2.le hs₀_mem.2⟩).le
            have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
              (f := fun s => η (t_k + s) - γ' (t_k + s))
              (f' := fun s => V' (η (t_k + s)) - V' (γ' (t_k + s)))
              (K := (L : ℝ)) (ε := 0) (δ := ‖η (t_k + 0) - γ' (t_k + 0)‖)
              (fun s hs => ((hode_s s ⟨hs.1, le_trans hs.2 hs₀_mem.2⟩).1.continuousAt.sub
                (hode_s s ⟨hs.1, le_trans hs.2 hs₀_mem.2⟩).2.continuousAt).continuousWithinAt)
              (fun s hs => ((hode_s s ⟨hs.1, le_trans hs.2.le hs₀_mem.2⟩).1.sub
                (hode_s s ⟨hs.1, le_trans hs.2.le hs₀_mem.2⟩).2).hasDerivWithinAt)
              (le_refl _)
              (fun s hs => by
                rw [add_zero]
                have hLip_s := (hLip' (t_k + s) (hmem_s s ⟨hs.1, le_trans hs.2.le hs₀_mem.2⟩)).2
                have hmem1 : η (t_k + s) ∈ closedBall (γ' (t_k + s)) r₁ :=
                  mem_closedBall.mpr (by rw [dist_eq_norm]; exact hle_r₁ s hs)
                have := hLip_s.dist_le_mul _ hmem1 _ (mem_closedBall_self hr₁.le)
                simpa [dist_eq_norm] using this)
              s₀ ⟨hs₀_mem.1, le_refl _⟩
            rw [sub_zero, gronwallBound_ε0, add_zero, hη_eq1 t_k ⟨by linarith [ht_k_nonneg], by linarith⟩] at hgron
            have hbound_lt : ‖η₁ t_k - γ' t_k‖ * Real.exp ((L : ℝ) * s₀) < r₁ := by
              have hx_lt : ‖x - γ' 0‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hx
              have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
              have hexp : Real.exp ((L : ℝ) * t_k) * Real.exp ((L : ℝ) * s₀) ≤ Real.exp ((L : ℝ) * T) := by
                rw [← Real.exp_add, ← mul_add]
                exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs₀_mem.2, htk1_le, htk1]) L.coe_nonneg)
              have hmul : ‖η₁ t_k - γ' t_k‖ * Real.exp ((L : ℝ) * s₀) ≤
                  Real.exp ((L : ℝ) * T) * ‖x - γ' 0‖ := by
                calc ‖η₁ t_k - γ' t_k‖ * Real.exp ((L : ℝ) * s₀)
                    ≤ (Real.exp ((L : ℝ) * t_k) * ‖x - γ' 0‖) * Real.exp ((L : ℝ) * s₀) :=
                      mul_le_mul_of_nonneg_right hη₁_dist (Real.exp_pos _).le
                  _ = (Real.exp ((L : ℝ) * t_k) * Real.exp ((L : ℝ) * s₀)) * ‖x - γ' 0‖ := by ring
                  _ ≤ Real.exp ((L : ℝ) * T) * ‖x - γ' 0‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
              have hlt_rs : Real.exp ((L : ℝ) * T) * ‖x - γ' 0‖ < r_safe / 2 := by
                calc Real.exp ((L : ℝ) * T) * ‖x - γ' 0‖ < Real.exp ((L : ℝ) * T) * δ :=
                      mul_lt_mul_of_pos_left hx_lt (Real.exp_pos _)
                  _ = r_safe / 2 := by dsimp only [δ]; field_simp
              have : r_safe ≤ r₁ := min_le_left _ _
              linarith
            linarith [hB_mem.2]
          have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
            (f := fun s => η (t_k + s) - γ' (t_k + s))
            (f' := fun s => V' (η (t_k + s)) - V' (γ' (t_k + s)))
            (K := (L : ℝ)) (ε := 0) (δ := ‖η (t_k + 0) - γ' (t_k + 0)‖)
            (fun s hs => ((hode_s s hs).1.continuousAt.sub (hode_s s hs).2.continuousAt).continuousWithinAt)
            (fun s hs => ((hode_s s (Ico_subset_Icc_self hs)).1.sub
              (hode_s s (Ico_subset_Icc_self hs)).2).hasDerivWithinAt)
            (le_refl _)
            (fun s hs => by
              rw [add_zero]
              have hLip_s := (hLip' (t_k + s) (hmem_s s (Ico_subset_Icc_self hs))).2
              have hmem1 : η (t_k + s) ∈ closedBall (γ' (t_k + s)) r₁ :=
                mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hstay_s s (Ico_subset_Icc_self hs)).le)
              have := hLip_s.dist_le_mul _ hmem1 _ (mem_closedBall_self hr₁.le)
              simpa [dist_eq_norm] using this)
            h ⟨hh_nonneg, le_refl _⟩
          rw [sub_zero, gronwallBound_ε0, add_zero, hη_eq1 t_k ⟨by linarith [ht_k_nonneg], by linarith⟩] at hgron
          have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
          rw [htk1]
          calc ‖η (t_k + h) - γ' (t_k + h)‖
              ≤ ‖η₁ t_k - γ' t_k‖ * Real.exp ((L : ℝ) * h) := hgron
            _ ≤ (Real.exp ((L : ℝ) * t_k) * ‖x - γ' 0‖) * Real.exp ((L : ℝ) * h) :=
                mul_le_mul_of_nonneg_right hη₁_dist (Real.exp_pos _).le
            _ = (Real.exp ((L : ℝ) * t_k) * Real.exp ((L : ℝ) * h)) * ‖x - γ' 0‖ := by ring
            _ = Real.exp ((L : ℝ) * (t_k + h)) * ‖x - γ' 0‖ := by rw [← Real.exp_add, ← mul_add]
        exact ⟨η, hη0, hη_ode, hstep_dist⟩
    -- Apply h_fwd forward to V, γ₀ and backward to -V, t ↦ γ₀(-t), then glue at 0!
    refine ⟨δ, hδ, ?_, fun x hx => ?_⟩
    · intro x hx
      have h1 : dist x p < δ := mem_ball.mp hx
      have h2 : (1 : ℝ) ≤ Real.exp ((L : ℝ) * T) := Real.one_le_exp (mul_nonneg L.coe_nonneg hT)
      have h3 : δ ≤ r_safe / 2 := div_le_div_of_nonneg_left hr_safe.le (by positivity) (by linarith)
      have h4 : r_safe ≤ r₁ := min_le_left _ _
      exact hr₁W p ⟨0, ⟨by linarith, hT⟩, hγ₀0⟩ (mem_closedBall.mpr (by linarith))
    · have hx0 : x ∈ ball (γ₀ 0) δ := by rwa [hγ₀0]
      obtain ⟨η_pos, hηp0, hηp_ode, _⟩ := h_fwd V γ₀ hV hγ₀_ode
        (fun t ht => ⟨hr₁W (γ₀ t) ⟨t, ht, rfl⟩, hLip (γ₀ t) ⟨t, ht, rfl⟩⟩)
        (fun t ht => hshort (γ₀ t) ⟨t, ht, rfl⟩) x hx0 M le_rfl
      have hneg_ode : ∀ t ∈ Icc (-T) T, γ₀ (-t) ∈ W ∧ HasDerivAt (fun s => γ₀ (-s)) (-V (γ₀ (-t))) t :=
        fun t ht => ⟨(hγ₀_ode (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1, by
          simpa [Function.comp_def] using
            (hγ₀_ode (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2.scomp t (hasDerivAt_neg t)⟩
      have hneg_Lip : ∀ t ∈ Icc (-T) T, closedBall (γ₀ (-t)) r₁ ⊆ W ∧
          LipschitzOnWith L (fun y => -V y) (closedBall (γ₀ (-t)) r₁) := fun t ht =>
        ⟨hr₁W (γ₀ (-t)) ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩,
         (hLip (γ₀ (-t)) ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩).neg⟩
      have hneg_short : ∀ t ∈ Icc (-T) T, ∀ y ∈ closedBall (γ₀ (-t)) r₂,
          ∃ η : ℝ → E, η 0 = y ∧ ∀ s ∈ Icc (-τ) τ, η s ∈ W ∧ HasDerivAt η (-V (η s)) s := by
        intro t ht y hy
        obtain ⟨η, hη0, hη_ode⟩ := hshort (γ₀ (-t)) ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩ y hy
        refine ⟨fun s => η (-s), by simpa using hη0, fun s hs => ?_⟩
        refine ⟨(hη_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1, ?_⟩
        simpa [Function.comp_def] using
          (hη_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.scomp s (hasDerivAt_neg s)
      obtain ⟨η_neg, hηn0, hηn_ode, _⟩ := h_fwd (fun y => -V y) (fun s => γ₀ (-s)) hV.neg
        hneg_ode hneg_Lip hneg_short x (by simpa using hx0) M le_rfl
      -- Glue η_pos (on t ≥ 0) and t ↦ η_neg(-t) (on t ≤ 0): they agree on [-τ/2, τ/2]!
      have h_agree0 : ∀ s ∈ Icc (-(τ / 2)) (τ / 2), η_pos s = η_neg (-s) := by
        refine ode_unique_Icc hW hV (by linarith : 0 ≤ τ / 2)
          (fun s hs => (hηp_ode s ⟨by linarith [hs.1], by linarith [hs.2, show 0 ≤ (M : ℝ) * h by positivity]⟩).1)
          (fun s hs => (hηn_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1, show 0 ≤ (M : ℝ) * h by positivity]⟩).1)
          (fun s hs => (hηp_ode s ⟨by linarith [hs.1], by linarith [hs.2, show 0 ≤ (M : ℝ) * h by positivity]⟩).2)
          (fun s hs => by
            have h1 := (hηn_ode (-s) ⟨by linarith [hs.2], by linarith [hs.1, show 0 ≤ (M : ℝ) * h by positivity]⟩).2
            simpa [Function.comp_def] using h1.scomp s (hasDerivAt_neg s))
          (by rw [neg_zero, hηp0, hηn0])
      let γ : ℝ → E := fun t => if 0 ≤ t then η_pos t else η_neg (-t)
      have hMh : (M : ℝ) * h = T := mul_div_cancel₀ T (ne_of_gt hM_pos)
      refine ⟨γ, by simp [γ, hηp0], fun t ht => ?_⟩
      by_cases ht0 : 0 ≤ t
      · have h1 := hηp_ode t ⟨by linarith, by linarith [ht.2, hMh]⟩
        have hγt : γ t = η_pos t := if_pos ht0
        rw [hγt]
        refine ⟨h1.1, h1.2.congr_of_eventuallyEq ?_⟩
        filter_upwards [Ioi_mem_nhds (by linarith : -(τ / 2) < t)] with u hu
        dsimp only [γ]
        split_ifs with hu0
        · rfl
        · exact (h_agree0 u ⟨hu.le, by linarith⟩).symm
      · push Not at ht0
        have h1 := hηn_ode (-t) ⟨by linarith, by linarith [ht.1, hMh]⟩
        have hγt : γ t = η_neg (-t) := if_neg (not_le_of_gt ht0)
        rw [hγt]
        refine ⟨h1.1, ?_⟩
        have hcomp : HasDerivAt (fun u => η_neg (-u)) (V (η_neg (-t))) t := by
          simpa [Function.comp_def] using h1.2.scomp t (hasDerivAt_neg t)
        refine hcomp.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds ht0] with u hu
        simp only [γ, if_neg (not_le_of_gt hu)]
  -- Take U = ⋃ p ∈ K, ball p (δ_p) and choose Φ classically
  have hpt_all : ∀ p : E, ∃ δ > (0 : ℝ), p ∈ K →
      ball p δ ⊆ W ∧ ∀ x ∈ ball p δ, ∃ γ : ℝ → E, γ 0 = x ∧
        ∀ t ∈ Icc (-T) T, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t := by
    intro p
    by_cases hp : p ∈ K
    · obtain ⟨δ, hδ, hsub, hex⟩ := hpt p hp
      exact ⟨δ, hδ, fun _ => ⟨hsub, hex⟩⟩
    · exact ⟨1, zero_lt_one, fun h => (hp h).elim⟩
  choose δ_of hδ_pos hball_of using hpt_all
  let U : Set E := ⋃ p ∈ K, ball p (δ_of p)
  have hU_open : IsOpen U := isOpen_biUnion fun p _ => isOpen_ball
  have hKU : K ⊆ U := fun p hp => mem_biUnion hp (mem_ball_self (hδ_pos p))
  have hUW : U ⊆ W := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact (hball_of p hp).1 hxp
  have hex_U : ∀ x ∈ U, ∃ γ : ℝ → E, γ 0 = x ∧
      ∀ t ∈ Icc (-T) T, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t := by
    intro x hx
    rcases mem_iUnion₂.mp hx with ⟨p, hp, hxp⟩
    exact (hball_of p hp).2 x hxp
  classical
  let Φ : ℝ → E → E := fun t x =>
    if hx : x ∈ U then (Classical.choose (hex_U x hx)) t else x
  refine ⟨U, Φ, hU_open, hKU, hUW, ?_, ?_⟩
  · intro x hx
    simp only [Φ, dif_pos hx]
    exact (Classical.choose_spec (hex_U x hx)).1
  · intro x hx t ht
    have heq : (fun s => Φ s x) = Classical.choose (hex_U x hx) := by
      ext s; simp only [Φ, dif_pos hx]
    have hpt_eq : Φ t x = Classical.choose (hex_U x hx) t := congrFun heq t
    rw [heq, hpt_eq]
    exact (Classical.choose_spec (hex_U x hx)).2 t ht

/-- Local Lipschitz bound and continuity for any local ODE flow on `[-T, T] × U`. -/
lemma flow_lipschitz_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t)
    {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ δ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ball x₀ δ ⊆ U ∧
      ∀ x ∈ ball x₀ δ, ∀ t ∈ Icc (-T) T,
        ‖Φ t x - Φ t x₀‖ ≤ Real.exp (L * |t|) * ‖x - x₀‖ := by
  have hcont₀ : ContinuousOn (fun t => Φ t x₀) (Icc (-T) T) :=
    fun t ht => (hΦ_ode x₀ hx₀ t ht).2.continuousAt.continuousWithinAt
  let Γ : Set E := (fun t => Φ t x₀) '' Icc (-T) T
  have hΓ_comp : IsCompact Γ := isCompact_Icc.image_of_continuousOn hcont₀
  have hΓW : Γ ⊆ W := Set.image_subset_iff.mpr fun t ht => (hΦ_ode x₀ hx₀ t ht).1
  obtain ⟨r, hr, L, _, hLip⟩ := lipschitzOnWith_of_contDiffOn_one_compact hW hV hΓ_comp hΓW
  obtain ⟨δ₀, hδ₀, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let δ : ℝ := min δ₀ (r / (2 * Real.exp ((L : ℝ) * T)))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, (L : ℝ), L.coe_nonneg, (ball_subset_ball (min_le_left _ _)).trans hballU, fun x hx => ?_⟩
  have hxU : x ∈ U := hballU (ball_subset_ball (min_le_left _ _) hx)
  have hx_norm : ‖x - x₀‖ < r / (2 * Real.exp ((L : ℝ) * T)) := by
    rw [← dist_eq_norm]
    exact lt_of_lt_of_le (mem_ball.mp hx) (min_le_right _ _)
  have hinit : ‖Φ 0 x - Φ 0 x₀‖ * Real.exp ((L : ℝ) * T) < r := by
    rw [hΦ0 x hxU, hΦ0 x₀ hx₀]
    have hlt := mul_lt_mul_of_pos_right hx_norm (Real.exp_pos ((L : ℝ) * T))
    have heq : r / (2 * Real.exp ((L : ℝ) * T)) * Real.exp ((L : ℝ) * T) = r / 2 := by field_simp
    linarith
  have hres := ode_dist_le_exp_mul hT hr L.coe_nonneg
    (fun t ht => (hΦ_ode x hxU t ht).2)
    (fun t ht => (hΦ_ode x₀ hx₀ t ht).2)
    (fun t ht y hy => by
      have := (hLip (Φ t x₀) ⟨t, ht, rfl⟩).dist_le_mul y hy (Φ t x₀) (mem_closedBall_self hr.le)
      simpa [dist_eq_norm] using this)
    hinit
  intro t ht
  simpa [hΦ0 x hxU, hΦ0 x₀ hx₀] using hres t ht

lemma continuousOn_flow_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ContinuousOn (Function.uncurry Φ) (Icc (-T) T ×ˢ U) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, L, hL, _, hlip⟩ := flow_lipschitz_near hW hU hV hT hΦ0 hΦ_ode hx₀
  have hcont_t : ContinuousAt (fun t => Φ t x₀) t₀ := (hΦ_ode x₀ hx₀ t₀ ht₀).2.continuousAt
  obtain ⟨δ_t, hδ_t, hclose_t⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (by linarith)
  let ρ : ℝ := min δ_t (min δ (ε / (2 * Real.exp (L * T))))
  have hρ : 0 < ρ := lt_min hδ_t (lt_min hδ (by positivity))
  refine ⟨ρ, hρ, fun ⟨t, x⟩ ⟨ht, hx⟩ hdist => ?_⟩
  have ht_dist : dist t t₀ < δ_t := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_dist : dist x x₀ < min δ (ε / (2 * Real.exp (L * T))) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hx_ball : x ∈ ball x₀ δ := mem_ball.mpr (lt_of_lt_of_le hx_dist (min_le_left _ _))
  have hx_eps : ‖x - x₀‖ < ε / (2 * Real.exp (L * T)) := by
    rw [← dist_eq_norm]; exact lt_of_lt_of_le hx_dist (min_le_right _ _)
  have h1 : dist (Φ t x) (Φ t x₀) < ε / 2 := by
    rw [dist_eq_norm]
    have hle := hlip x hx_ball t ht
    have hexp : Real.exp (L * |t|) ≤ Real.exp (L * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hL)
    calc ‖Φ t x - Φ t x₀‖ ≤ Real.exp (L * |t|) * ‖x - x₀‖ := hle
      _ ≤ Real.exp (L * T) * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
      _ < Real.exp (L * T) * (ε / (2 * Real.exp (L * T))) := mul_lt_mul_of_pos_left hx_eps (Real.exp_pos _)
      _ = ε / 2 := by field_simp
  have h2 : dist (Φ t x₀) (Φ t₀ x₀) < ε / 2 := hclose_t ht_dist
  exact lt_of_le_of_lt (dist_triangle (Φ t x) (Φ t x₀) (Φ t₀ x₀)) (by linarith)

/-! ### 5. Linear variational ODE, `C^1` derivative, and `C^∞` bootstrap -/

/-- Global existence on `[-T, T]` for the linear operator ODE `M'(t) = B(t) ∘ M(t)`, `M(0) = id`,
where `B : ℝ → (E →L[ℝ] E)` is continuous on `[-T, T]`. -/
lemma exists_linear_ode_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) {B : ℝ → (E →L[ℝ] E)} (hB : ContinuousOn B (Icc (-T) T)) :
    ∃ M : ℝ → (E →L[ℝ] E),
      M 0 = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ Icc (-T) T, HasDerivAt M ((B t).comp (M t)) t := by
  -- Extend B continuously to all of ℝ by clamping to [-T, T]
  let clamp : ℝ → ℝ := fun t => max (-T) (min T t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (-T) T := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Icc (-T) T, clamp t = t := fun t ht => by
    dsimp only [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let B' : ℝ → (E →L[ℝ] E) := fun t => B (clamp t)
  have hB'_cont : Continuous B' := hB.comp_continuous hclamp_cont hclamp_mem
  -- Bound ‖B' t‖ ≤ K for all t ∈ ℝ using compactness of [-T, T]
  obtain ⟨K_val, hK_val⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hB
  let K : NNReal := ⟨max K_val 0, le_max_right _ _⟩
  have hB'_bd : ∀ t : ℝ, ‖B' t‖ ≤ (K : ℝ) := fun t =>
    (hK_val (clamp t) (hclamp_mem t)).trans (le_max_left _ _)
  -- Step size h = (T + 1) / N ≤ 1 / (4 * (K + 1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ((K : ℝ) + 1) * (T + 1))
  let N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  let h : ℝ := (T + 1) / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / (4 * ((K : ℝ) + 1)) := by
    have h1 : 4 * ((K : ℝ) + 1) * (T + 1) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    rw [div_le_div_iff₀ hN_pos (by positivity : (0 : ℝ) < 4 * ((K : ℝ) + 1))]
    linarith
  -- Single-step Picard-Lindelöf solver on [t₀, t₀ + h] for any linear operator ODE A' = F(t) ∘ A
  have h_step : ∀ (F : ℝ → (E →L[ℝ] E)), Continuous F → (∀ t, ‖F t‖ ≤ (K : ℝ)) →
      ∀ (t₀ : ℝ) (A₀ : E →L[ℝ] E),
      ∃ M : ℝ → (E →L[ℝ] E), M t₀ = A₀ ∧
        ∀ t ∈ Icc t₀ (t₀ + h), HasDerivWithinAt M ((F t).comp (M t)) (Icc t₀ (t₀ + h)) t := by
    intro F hF hFbd t₀ A₀
    let a : NNReal := ⟨‖A₀‖ + 1, by positivity⟩
    let L : NNReal := ⟨(K : ℝ) * (2 * ‖A₀‖ + 1), by positivity⟩
    have hpl : IsPicardLindelof (fun t (A : E →L[ℝ] E) => (F t).comp A)
        (tmin := t₀) (tmax := t₀ + h) ⟨t₀, left_mem_Icc.mpr (by linarith)⟩ A₀ a 0 L K :=
      { lipschitzOnWith := fun t _ => LipschitzOnWith.of_dist_le_mul fun A₁ _ A₂ _ => by
          rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (hFbd t) (norm_nonneg _))
        continuousOn := fun A _ =>
          ((ContinuousLinearMap.compL ℝ E E E).flip A).continuous.comp hF |>.continuousOn
        norm_le := fun t _ A hA => by
          have hAn : ‖A‖ ≤ 2 * ‖A₀‖ + 1 := by
            have h1 : ‖A - A₀‖ ≤ ‖A₀‖ + 1 := by
              have hcl := mem_closedBall.mp hA
              rw [dist_eq_norm] at hcl
              exact hcl
            linarith [norm_sub_norm_le A A₀]
          calc ‖(F t).comp A‖ ≤ ‖F t‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (K : ℝ) * (2 * ‖A₀‖ + 1) := mul_le_mul (hFbd t) hAn (norm_nonneg _) K.coe_nonneg
        mul_max_le := by
          have hmax : max (t₀ + h - t₀) (t₀ - t₀) = h := by
            rw [add_sub_cancel_left, sub_self, max_eq_left hh_pos.le]
          rw [hmax]
          change (K : ℝ) * (2 * ‖A₀‖ + 1) * h ≤ (‖A₀‖ + 1) - 0
          rw [sub_zero]
          have h1 : (K : ℝ) * (2 * ‖A₀‖ + 1) * h ≤ (K : ℝ) * (2 * ‖A₀‖ + 1) * (1 / (4 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hh_le (by positivity)
          have h2 : (K : ℝ) / (4 * ((K : ℝ) + 1)) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]; linarith [K.coe_nonneg]
          have h3 : (K : ℝ) * (2 * ‖A₀‖ + 1) * (1 / (4 * ((K : ℝ) + 1))) =
              ((K : ℝ) / (4 * ((K : ℝ) + 1))) * (2 * ‖A₀‖ + 1) := by ring
          nlinarith [norm_nonneg A₀] }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  -- Glue k steps on [0, k * h] for any F
  have h_chain : ∀ (F : ℝ → (E →L[ℝ] E)), Continuous F → (∀ t, ‖F t‖ ≤ (K : ℝ)) →
      ∀ k : ℕ, 1 ≤ k → ∃ M : ℝ → (E →L[ℝ] E), M 0 = ContinuousLinearMap.id ℝ E ∧
        ∀ t ∈ Icc 0 ((k : ℝ) * h), HasDerivWithinAt M ((F t).comp (M t)) (Icc 0 ((k : ℝ) * h)) t := by
    intro F hF hFbd k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        simpa using h_step F hF hFbd 0 (ContinuousLinearMap.id ℝ E)
      · obtain ⟨M₁, hM₁0, hM₁d⟩ := ih (Nat.pos_of_ne_zero hk0)
        set t_k : ℝ := (k : ℝ) * h
        have ht_k_pos : 0 < t_k := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) hh_pos
        obtain ⟨M₂, hM₂0, hM₂d⟩ := h_step F hF hFbd t_k (M₁ t_k)
        let M : ℝ → (E →L[ℝ] E) := fun t => if t ≤ t_k then M₁ t else M₂ t
        have htk1 : ((k + 1 : ℕ) : ℝ) * h = t_k + h := by push_cast; ring
        refine ⟨M, by simp [M, ht_k_pos.le, hM₁0], fun t ht => ?_⟩
        rw [htk1] at ht ⊢
        rcases lt_trichotomy t t_k with hlt | rfl | hgt
        · have h1 := hM₁d t ⟨ht.1, hlt.le⟩
          have hmem : Icc 0 t_k ∈ 𝓝[Icc 0 (t_k + h)] t :=
            mem_nhdsWithin.mpr ⟨Iio t_k, isOpen_Iio, hlt, fun u ⟨hu1, hu2⟩ => ⟨hu2.1, le_of_lt hu1⟩⟩
          have h1' := h1.mono_of_mem_nhdsWithin hmem
          have heq : M t = M₁ t := if_pos hlt.le
          rw [heq]
          refine h1'.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu => if_pos hu.2) heq
        · -- Junction t = t_k: combine left derivative from M₁ and right derivative from M₂!
          have h1 := hM₁d t_k ⟨ht_k_pos.le, le_rfl⟩
          have h2 := hM₂d t_k ⟨le_rfl, by linarith⟩
          have h1_Iic : HasDerivWithinAt M ((F t_k).comp (M t_k)) (Iic t_k) t_k := by
            have hmem : Icc 0 t_k ∈ 𝓝[Iic t_k] t_k :=
              mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht_k_pos, fun u ⟨hu1, hu2⟩ => ⟨le_of_lt hu1, hu2⟩⟩
            have h1' := h1.mono_of_mem_nhdsWithin hmem
            have heq : M t_k = M₁ t_k := if_pos le_rfl
            rw [heq]
            exact h1'.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu => if_pos hu.2) heq
          have h2_Ici : HasDerivWithinAt M ((F t_k).comp (M t_k)) (Ici t_k) t_k := by
            have hmem : Icc t_k (t_k + h) ∈ 𝓝[Ici t_k] t_k :=
              mem_nhdsWithin.mpr ⟨Iio (t_k + h), isOpen_Iio, show t_k < t_k + h by linarith, fun u ⟨hu1, hu2⟩ => ⟨hu2, le_of_lt hu1⟩⟩
            have h2' := h2.mono_of_mem_nhdsWithin hmem
            have heq : M t_k = M₂ t_k := by simp only [M, if_pos le_rfl, hM₂0]
            rw [heq]
            refine h2'.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu => ?_) heq
            dsimp only [M]
            split_ifs with hle
            · have : u = t_k := le_antisymm hle hu.1; rw [this, hM₂0]
            · rfl
          have hat : HasDerivAt M ((F t_k).comp (M t_k)) t_k := by
            rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := t_k)]
            exact h1_Iic.union h2_Ici
          exact hat.hasDerivWithinAt
        · have h2 := hM₂d t ⟨hgt.le, ht.2⟩
          have hmem : Icc t_k (t_k + h) ∈ 𝓝[Icc 0 (t_k + h)] t :=
            mem_nhdsWithin.mpr ⟨Ioi t_k, isOpen_Ioi, hgt, fun u ⟨hu1, hu2⟩ => ⟨le_of_lt hu1, hu2.2⟩⟩
          have h2' := h2.mono_of_mem_nhdsWithin hmem
          have heq : M t = M₂ t := if_neg (not_le_of_gt hgt)
          rw [heq]
          refine h2'.congr_of_eventuallyEq ?_ heq
          have hmem2 : Ioi t_k ∈ 𝓝[Icc 0 (t_k + h)] t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hgt)
          exact Filter.eventually_of_mem hmem2 fun u hu => if_neg (not_le_of_gt hu)
  -- Apply h_chain forward to B' and backward to t ↦ -B'(-t)
  have hN1 : 1 ≤ N := le_max_right N₀ 1
  have hNh : (N : ℝ) * h = T + 1 := mul_div_cancel₀ (T + 1) (ne_of_gt hN_pos)
  obtain ⟨M_pos, hMp0, hMpd⟩ := h_chain B' hB'_cont hB'_bd N hN1
  obtain ⟨M_neg, hMn0, hMnd⟩ := h_chain (fun t => -B' (-t))
    (hB'_cont.comp continuous_neg).neg (fun t => by rw [norm_neg]; exact hB'_bd (-t)) N hN1
  rw [hNh] at hMpd hMnd
  let M : ℝ → (E →L[ℝ] E) := fun t => if 0 ≤ t then M_pos t else M_neg (-t)
  refine ⟨M, by simp [M, hMp0], fun t ht => ?_⟩
  have hBt : B' t = B t := by dsimp only [B']; rw [hclamp_eq t ht]
  rw [← hBt]
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have h1 := hMnd (-t) ⟨by linarith, by linarith [ht.1]⟩
    have h1_at : HasDerivAt M_neg ((-B' (-(-t))).comp (M_neg (-t))) (-t) :=
      h1.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith [ht.1]))
    have hcomp : HasDerivAt (fun u => M_neg (-u)) ((B' t).comp (M_neg (-t))) t := by
      have hc := h1_at.scomp t (hasDerivAt_neg t)
      simpa [Function.comp_def, neg_neg, ContinuousLinearMap.neg_comp] using hc
    have heq : M t = M_neg (-t) := if_neg (not_le_of_gt hlt)
    rw [heq]
    exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun u hu =>
      if_neg (not_le_of_gt hu))
  · -- t = 0: combine left derivative from M_neg(-·) and right derivative from M_pos
    have hR : HasDerivWithinAt M ((B' 0).comp (M 0)) (Ici 0) 0 := by
      have hmem : Icc 0 (T + 1) ∈ 𝓝[Ici 0] 0 :=
        mem_nhdsWithin.mpr ⟨Iio (T + 1), isOpen_Iio, show (0 : ℝ) < T + 1 by linarith, fun u ⟨hu1, hu2⟩ => ⟨hu2, le_of_lt hu1⟩⟩
      have h1 := (hMpd 0 ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin hmem
      have heq : M 0 = M_pos 0 := if_pos le_rfl
      rw [heq]
      exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu => if_pos hu.1) heq
    have hL : HasDerivWithinAt M ((B' 0).comp (M 0)) (Iic 0) 0 := by
      have hmem : Icc (-(T + 1)) 0 ∈ 𝓝[Iic 0] 0 :=
        mem_nhdsWithin.mpr ⟨Ioi (-(T + 1)), isOpen_Ioi, show -(T + 1) < (0 : ℝ) by linarith, fun u ⟨hu1, hu2⟩ => ⟨le_of_lt hu1, hu2⟩⟩
      have h0 : HasDerivWithinAt M_neg ((-B' (-(-0))).comp (M_neg (-0))) (Icc 0 (T + 1)) (-0) := by
        simpa [neg_zero] using hMnd 0 ⟨le_rfl, by linarith⟩
      have hneg_map : MapsTo Neg.neg (Icc (-(T + 1)) 0) (Icc 0 (T + 1)) :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hcomp : HasDerivWithinAt (fun u => M_neg (-u)) ((B' 0).comp (M_neg (-0))) (Icc (-(T + 1)) 0) 0 := by
        have hc := h0.scomp 0 (hasDerivWithinAt_neg 0 (Icc (-(T + 1)) 0)) hneg_map
        simpa [Function.comp_def, neg_zero, ContinuousLinearMap.neg_comp] using hc
      have h1 := hcomp.mono_of_mem_nhdsWithin hmem
      have heq : M 0 = M_neg (-0) := by simp only [M, neg_zero, if_pos le_rfl, hMp0, hMn0]
      rw [heq]
      refine h1.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun u hu => ?_) heq
      dsimp only [M]
      split_ifs with hle
      · have : u = 0 := le_antisymm hu.2 hle; rw [this, neg_zero, hMp0, hMn0]
      · rfl
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact hL.union hR
  · have h1 := hMpd t ⟨by linarith, by linarith [ht.2]⟩
    have h1_at : HasDerivAt M_pos ((B' t).comp (M_pos t)) t :=
      h1.hasDerivAt (Icc_mem_nhds hgt (by linarith [ht.2]))
    have heq : M t = M_pos t := if_pos hgt.le
    rw [heq]
    exact h1_at.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun u hu =>
      if_pos hu.le)

/-- `C^1` spatial Fréchet derivative of a local flow: `fderiv ℝ (Φ t) x₀ = M t`, where `M` solves
the linear variational ODE `M' = DV(Φ t x₀) ∘ M`, `M 0 = id`. -/
theorem hasFDerivAt_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t)
    {x₀ : E} (hx₀ : x₀ ∈ U) {M : ℝ → (E →L[ℝ] E)}
    (hM0 : M 0 = ContinuousLinearMap.id ℝ E)
    (hMode : ∀ t ∈ Icc (-T) T, HasDerivAt M ((fderiv ℝ V (Φ t x₀)).comp (M t)) t) :
    ∀ t ∈ Icc (-T) T, HasFDerivAt (Φ t) (M t) x₀ := by
  have hcont₀ : ContinuousOn (fun t => Φ t x₀) (Icc (-T) T) :=
    fun t ht => (hΦ_ode x₀ hx₀ t ht).2.continuousAt.continuousWithinAt
  let Γ : Set E := (fun t => Φ t x₀) '' Icc (-T) T
  have hΓ_comp : IsCompact Γ := isCompact_Icc.image_of_continuousOn hcont₀
  have hΓW : Γ ⊆ W := Set.image_subset_iff.mpr fun t ht => (hΦ_ode x₀ hx₀ t ht).1
  obtain ⟨r₁, hr₁, L_lip, hr₁W, hLip⟩ := lipschitzOnWith_of_contDiffOn_one_compact hW hV hΓ_comp hΓW
  obtain ⟨δ_lip, hδ_lip, L, hL, hball_U, hlip_flow⟩ := flow_lipschitz_near hW hU hV hT hΦ0 hΦ_ode hx₀
  -- Bound ‖fderiv ℝ V q‖ ≤ K_fd for q ∈ Γ
  have hfd_cont : ContinuousOn (fderiv ℝ V) W := hV.continuousOn_fderiv_of_isOpen hW le_rfl
  obtain ⟨K_val, hK_val⟩ := hΓ_comp.exists_bound_of_continuousOn (hfd_cont.mono hΓW)
  let K : ℝ := max K_val 0
  have hK : 0 ≤ K := le_max_right _ _
  have hfd_bd : ∀ t ∈ Icc (-T) T, ‖fderiv ℝ V (Φ t x₀)‖ ≤ K := fun t ht =>
    (hK_val (Φ t x₀) ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  -- Uniform continuity of fderiv ℝ V near compact Γ ⊆ W
  have hfd_unif : ∀ η > 0, ∃ ρ > 0, ρ ≤ r₁ ∧ ∀ q ∈ Γ, ∀ z ∈ closedBall q ρ,
      ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η := by
    intro η hη
    have hpt : ∀ q ∈ Γ, ∃ ρ > 0, 2 * ρ ≤ r₁ ∧ ∀ z ∈ closedBall q (2 * ρ),
        ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η / 2 := by
      intro q hq
      have hcat := hfd_cont.continuousAt (hW.mem_nhds (hΓW hq))
      obtain ⟨ρ', hρ', hclose⟩ := Metric.continuousAt_iff.mp hcat (η / 2) (by linarith)
      let ρ := min (r₁ / 2) (ρ' / 4)
      refine ⟨ρ, lt_min (by linarith) (by linarith), by have := min_le_left (r₁ / 2) (ρ' / 4); linarith,
        fun z hz => ?_⟩
      have hlt : dist z q < ρ' := lt_of_le_of_lt (mem_closedBall.mp hz) (by
        have := min_le_right (r₁ / 2) (ρ' / 4); linarith)
      exact (by simpa [dist_eq_norm] using (hclose hlt).le)
    have hpt_all : ∀ q : E, ∃ ρ > 0, q ∈ Γ → 2 * ρ ≤ r₁ ∧ ∀ z ∈ closedBall q (2 * ρ),
        ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η / 2 := fun q => by
      by_cases hq : q ∈ Γ
      · obtain ⟨ρ, hρ, h1, h2⟩ := hpt q hq; exact ⟨ρ, hρ, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨1, zero_lt_one, fun h => (hq h).elim⟩
    choose ρ_of hρ_pos hρ_spec using hpt_all
    obtain ⟨s, hsΓ, hs_fin, hcov⟩ := hΓ_comp.elim_finite_subcover_image
      (fun q _ => isOpen_ball (x := q) (ε := ρ_of q))
      (fun q hq => mem_biUnion hq (mem_ball_self (hρ_pos q)))
    let sf : Finset E := hs_fin.toFinset
    have hΓne : Γ.Nonempty := ⟨Φ 0 x₀, 0, ⟨by linarith, hT⟩, rfl⟩
    have hsf_ne : sf.Nonempty := by
      rcases hΓne with ⟨q, hq⟩
      rcases mem_iUnion₂.mp (hcov hq) with ⟨q', hq', _⟩
      exact ⟨q', hs_fin.mem_toFinset.mpr hq'⟩
    let ρ : ℝ := sf.inf' hsf_ne ρ_of
    have hρ : 0 < ρ := (Finset.lt_inf'_iff hsf_ne).mpr fun q _ => hρ_pos q
    refine ⟨ρ, hρ, ?_, fun q hq z hz => ?_⟩
    · rcases hsf_ne with ⟨q', hq'⟩
      have h1 : ρ ≤ ρ_of q' := Finset.inf'_le _ hq'
      have h2 := (hρ_spec q' (hsΓ (hs_fin.mem_toFinset.mp hq'))).1
      linarith
    · rcases mem_iUnion₂.mp (hcov hq) with ⟨q', hq's, hqq'⟩
      have hρq' : ρ ≤ ρ_of q' := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hq's)
      have hqq'_lt : dist q q' < ρ_of q' := mem_ball.mp hqq'
      have hzq' : z ∈ closedBall q' (2 * ρ_of q') :=
        mem_closedBall.mpr (by linarith [dist_triangle z q q', mem_closedBall.mp hz])
      have hqq'_cl : q ∈ closedBall q' (2 * ρ_of q') := mem_closedBall.mpr (by linarith [hρ_pos q'])
      have h1 := (hρ_spec q' (hsΓ hq's)).2 z hzq'
      have h2 := (hρ_spec q' (hsΓ hq's)).2 q hqq'_cl
      calc ‖fderiv ℝ V z - fderiv ℝ V q‖
          = ‖(fderiv ℝ V z - fderiv ℝ V q') - (fderiv ℝ V q - fderiv ℝ V q')‖ := by abel_nf
        _ ≤ ‖fderiv ℝ V z - fderiv ℝ V q'‖ + ‖fderiv ℝ V q - fderiv ℝ V q'‖ := norm_sub_le _ _
        _ ≤ η / 2 + η / 2 := add_le_add h1 h2
        _ = η := by ring
  -- Now prove HasFDerivAt (Φ t) (M t) x₀ via isLittleO_iff!
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let C_scale : ℝ := Real.exp (L * T) * ((T + 1) * Real.exp (K * T))
  have hC_pos : 0 < C_scale := by positivity
  let η : ℝ := ε / C_scale
  have hη : 0 < η := by positivity
  obtain ⟨ρ, hρ, hρ_r₁, hfd_close⟩ := hfd_unif η hη
  let δ : ℝ := min δ_lip (ρ / Real.exp (L * T))
  have hδ : 0 < δ := lt_min hδ_lip (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh_lt : ‖h‖ < δ := by simpa [dist_eq_norm] using mem_ball.mp hh
  have hx_ball : x₀ + h ∈ ball x₀ δ_lip := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hh_lt (min_le_left _ _)
  have hxU : x₀ + h ∈ U := hball_U hx_ball
  -- Remainder R(s) = Φ s (x₀ + h) - Φ s x₀ - M s h
  let R : ℝ → E := fun s => Φ s (x₀ + h) - Φ s x₀ - M s h
  let R' : ℝ → E := fun s => V (Φ s (x₀ + h)) - V (Φ s x₀) - (fderiv ℝ V (Φ s x₀)) (M s h)
  have hR0 : R 0 = 0 := by simp [R, hΦ0 _ hxU, hΦ0 _ hx₀, hM0]
  have hR_deriv : ∀ s ∈ Icc (-T) T, HasDerivAt R (R' s) s := fun s hs => by
    have h1 := (hΦ_ode (x₀ + h) hxU s hs).2
    have h2 := (hΦ_ode x₀ hx₀ s hs).2
    have h3 : HasDerivAt (fun y => M y h) (((fderiv ℝ V (Φ s x₀)).comp (M s)) h) s := by
      simpa using (hMode s hs).clm_apply (hasDerivAt_const s h)
    exact (h1.sub h2).sub h3
  have hR_cont : ContinuousOn R (Icc (-T) T) := fun s hs => (hR_deriv s hs).continuousAt.continuousWithinAt
  have hR_bd : ∀ s ∈ Icc (-T) T, ‖R' s‖ ≤ K * ‖R s‖ + η * Real.exp (L * T) * ‖h‖ := by
    intro s hs
    have hdx_le : ‖Φ s (x₀ + h) - Φ s x₀‖ ≤ Real.exp (L * T) * ‖h‖ := by
      have h1 := hlip_flow (x₀ + h) hx_ball s hs
      rw [add_sub_cancel_left] at h1
      have hexp : Real.exp (L * |s|) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hL)
      exact h1.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg h))
    have hdx_lt_ρ : ‖Φ s (x₀ + h) - Φ s x₀‖ ≤ ρ := by
      have h2 : ‖h‖ ≤ ρ / Real.exp (L * T) := (lt_of_lt_of_le hh_lt (min_le_right _ _)).le
      calc ‖Φ s (x₀ + h) - Φ s x₀‖ ≤ Real.exp (L * T) * ‖h‖ := hdx_le
        _ ≤ Real.exp (L * T) * (ρ / Real.exp (L * T)) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = ρ := mul_div_cancel₀ ρ (ne_of_gt (Real.exp_pos _))
    -- MVT on g(z) = V(z) - fderiv V (Φ s x₀) z on closedBall (Φ s x₀) ρ
    have hg_mvt : ‖V (Φ s (x₀ + h)) - V (Φ s x₀) - fderiv ℝ V (Φ s x₀) (Φ s (x₀ + h) - Φ s x₀)‖ ≤
        η * ‖Φ s (x₀ + h) - Φ s x₀‖ := by
      let g : E → E := fun z => V z - fderiv ℝ V (Φ s x₀) z
      have hsubW : closedBall (Φ s x₀) ρ ⊆ W :=
        (closedBall_subset_closedBall hρ_r₁).trans (hr₁W (Φ s x₀) ⟨s, hs, rfl⟩)
      have hg_fderiv : ∀ z ∈ closedBall (Φ s x₀) ρ,
          HasFDerivAt g (fderiv ℝ V z - fderiv ℝ V (Φ s x₀)) z := fun z hz =>
        ((hV.differentiableOn one_ne_zero z (hsubW hz)).differentiableAt (hW.mem_nhds (hsubW hz))).hasFDerivAt.sub
          (fderiv ℝ V (Φ s x₀)).hasFDerivAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := g) (f' := fun z => fderiv ℝ V z - fderiv ℝ V (Φ s x₀))
        (fun z hz => (hg_fderiv z hz).hasFDerivWithinAt)
        (fun z hz => hfd_close (Φ s x₀) ⟨s, hs, rfl⟩ z hz)
        (convex_closedBall (Φ s x₀) ρ)
        (mem_closedBall_self hρ.le)
        (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hdx_lt_ρ))
      simpa [g, map_sub, sub_sub_sub_comm] using hmvt
    have hsplit : R' s = fderiv ℝ V (Φ s x₀) (R s) +
        (V (Φ s (x₀ + h)) - V (Φ s x₀) - fderiv ℝ V (Φ s x₀) (Φ s (x₀ + h) - Φ s x₀)) := by
      simp only [R', R, map_sub]; abel
    rw [hsplit]
    calc ‖fderiv ℝ V (Φ s x₀) (R s) +
            (V (Φ s (x₀ + h)) - V (Φ s x₀) - fderiv ℝ V (Φ s x₀) (Φ s (x₀ + h) - Φ s x₀))‖
        ≤ ‖fderiv ℝ V (Φ s x₀) (R s)‖ +
          ‖V (Φ s (x₀ + h)) - V (Φ s x₀) - fderiv ℝ V (Φ s x₀) (Φ s (x₀ + h) - Φ s x₀)‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ V (Φ s x₀)‖ * ‖R s‖ + η * ‖Φ s (x₀ + h) - Φ s x₀‖ :=
          add_le_add (ContinuousLinearMap.le_opNorm _ _) hg_mvt
      _ ≤ K * ‖R s‖ + η * (Real.exp (L * T) * ‖h‖) :=
          add_le_add (mul_le_mul_of_nonneg_right (hfd_bd s hs) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hdx_le hη.le)
      _ = K * ‖R s‖ + η * Real.exp (L * T) * ‖h‖ := by ring
  have hgron := norm_le_gronwall_abs hT hR_cont hR_deriv (by rw [hR0, norm_zero]) hR_bd t ht
  -- Bound gronwallBound 0 K ε₀ |t| ≤ ε₀ * (T + 1) * exp (K * T)
  have hgb_le : ∀ (ε₀ : ℝ), 0 ≤ ε₀ → gronwallBound 0 K ε₀ |t| ≤ ε₀ * ((T + 1) * Real.exp (K * T)) := by
    intro ε₀ hε₀
    unfold gronwallBound
    split_ifs with hK0
    · simp only [zero_add]
      have ht_le : |t| ≤ T := abs_le.mpr ht
      have hexp1 : (1 : ℝ) ≤ Real.exp (K * T) := Real.one_le_exp (mul_nonneg hK hT)
      have hmul1 : |t| ≤ (T + 1) * Real.exp (K * T) := by nlinarith
      nlinarith
    · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
      rw [zero_mul, zero_add]
      -- (exp (K * |t|) - 1) / K ≤ |t| * exp (K * |t|) ≤ (T + 1) * exp (K * T)!
      have hexp_sub : Real.exp (K * |t|) - 1 ≤ K * |t| * Real.exp (K * |t|) := by
        have h1 : 1 - Real.exp (-(K * |t|)) ≤ K * |t| := by
          have := Real.add_one_le_exp (-(K * |t|))
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * |t|)).le
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      have hdiv : (Real.exp (K * |t|) - 1) / K ≤ |t| * Real.exp (K * |t|) := by
        rw [div_le_iff₀ hKpos]
        linarith
      have ht_le : |t| ≤ T := abs_le.mpr ht
      have hexp_le : Real.exp (K * |t|) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le hK)
      have hmul_le : |t| * Real.exp (K * |t|) ≤ (T + 1) * Real.exp (K * T) :=
        mul_le_mul (by linarith) hexp_le (Real.exp_pos _).le (by linarith)
      calc ε₀ / K * (Real.exp (K * |t|) - 1)
          = ε₀ * ((Real.exp (K * |t|) - 1) / K) := by ring
        _ ≤ ε₀ * ((T + 1) * Real.exp (K * T)) := mul_le_mul_of_nonneg_left (hdiv.trans hmul_le) hε₀
  calc ‖Φ t (x₀ + h) - Φ t x₀ - M t h‖
      = ‖R t‖ := rfl
    _ ≤ gronwallBound 0 K (η * Real.exp (L * T) * ‖h‖) |t| := hgron
    _ ≤ (η * Real.exp (L * T) * ‖h‖) * ((T + 1) * Real.exp (K * T)) := hgb_le _ (by positivity)
    _ = (η * C_scale) * ‖h‖ := by dsimp only [C_scale]; ring
    _ = ε * ‖h‖ := by dsimp only [η]; rw [div_mul_cancel₀ ε (ne_of_gt hC_pos)]

/-- Joint continuity of `(t, x) ↦ fderiv ℝ (Φ t) x` on `[-T, T] × U` for a `C^1` vector field. -/
lemma continuousOn_fderiv_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (Icc (-T) T ×ˢ U) := by
  have hfd_cont : ContinuousOn (fderiv ℝ V) W := hV.continuousOn_fderiv_of_isOpen hW le_rfl
  -- Choose variational solution M_of x for each x ∈ U
  have hex_M : ∀ x : E, ∃ M : ℝ → (E →L[ℝ] E),
      x ∈ U → M 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t ∈ Icc (-T) T, HasDerivAt M ((fderiv ℝ V (Φ t x)).comp (M t)) t) ∧
        (∀ t ∈ Icc (-T) T, fderiv ℝ (Φ t) x = M t) := by
    intro x
    by_cases hx : x ∈ U
    · have hB : ContinuousOn (fun t => fderiv ℝ V (Φ t x)) (Icc (-T) T) :=
        hfd_cont.comp (fun t ht => (hΦ_ode x hx t ht).2.continuousAt.continuousWithinAt)
          (fun t ht => (hΦ_ode x hx t ht).1)
      obtain ⟨M, hM0, hMode⟩ := exists_linear_ode_sol hT hB
      refine ⟨M, fun _ => ⟨hM0, hMode, fun t ht =>
        (hasFDerivAt_flow hW hU hV hT hΦ0 hΦ_ode hx hM0 hMode t ht).fderiv⟩⟩
    · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
  choose M_of hM_spec using hex_M
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hM₀0, hM₀ode, hM₀eq⟩ := hM_spec x₀ hx₀
  have hcont₀ : ContinuousOn (fun t => Φ t x₀) (Icc (-T) T) :=
    fun t ht => (hΦ_ode x₀ hx₀ t ht).2.continuousAt.continuousWithinAt
  let Γ : Set E := (fun t => Φ t x₀) '' Icc (-T) T
  have hΓ_comp : IsCompact Γ := isCompact_Icc.image_of_continuousOn hcont₀
  have hΓW : Γ ⊆ W := Set.image_subset_iff.mpr fun t ht => (hΦ_ode x₀ hx₀ t ht).1
  obtain ⟨δ_lip, hδ_lip, L, hL, hball_U, hlip_flow⟩ := flow_lipschitz_near hW hU hV hT hΦ0 hΦ_ode hx₀
  obtain ⟨K_val, hK_val⟩ := hΓ_comp.exists_bound_of_continuousOn (hfd_cont.mono hΓW)
  let K : ℝ := max K_val 0 + 1
  have hK_pos : 0 < K := by positivity
  -- Uniform continuity of fderiv ℝ V near Γ
  have hfd_unif : ∀ η > 0, ∃ ρ > 0, ∀ q ∈ Γ, ∀ z ∈ closedBall q ρ,
      ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η := by
    intro η hη
    have hpt : ∀ q ∈ Γ, ∃ ρ > 0, ∀ z ∈ closedBall q (2 * ρ),
        ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η / 2 := by
      intro q hq
      obtain ⟨ρ', hρ', hclose⟩ := Metric.continuousAt_iff.mp
        (hfd_cont.continuousAt (hW.mem_nhds (hΓW hq))) (η / 2) (by linarith)
      exact ⟨ρ' / 4, by linarith, fun z hz => by
        have hlt : dist z q < ρ' := lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
        simpa [dist_eq_norm] using (hclose hlt).le⟩
    have hpt_all : ∀ q : E, ∃ ρ > 0, q ∈ Γ → ∀ z ∈ closedBall q (2 * ρ),
        ‖fderiv ℝ V z - fderiv ℝ V q‖ ≤ η / 2 := fun q => by
      by_cases hq : q ∈ Γ
      · obtain ⟨ρ, hρ, h2⟩ := hpt q hq; exact ⟨ρ, hρ, fun _ => h2⟩
      · exact ⟨1, zero_lt_one, fun h => (hq h).elim⟩
    choose ρ_of hρ_pos hρ_spec using hpt_all
    obtain ⟨s, hsΓ, hs_fin, hcov⟩ := hΓ_comp.elim_finite_subcover_image
      (fun q _ => isOpen_ball (x := q) (ε := ρ_of q))
      (fun q hq => mem_biUnion hq (mem_ball_self (hρ_pos q)))
    let sf : Finset E := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      rcases mem_iUnion₂.mp (hcov ⟨0, ⟨by linarith, hT⟩, rfl⟩) with ⟨q', hq', _⟩
      exact ⟨q', hs_fin.mem_toFinset.mpr hq'⟩
    let ρ : ℝ := sf.inf' hsf_ne ρ_of
    refine ⟨ρ, (Finset.lt_inf'_iff hsf_ne).mpr fun q _ => hρ_pos q, fun q hq z hz => ?_⟩
    rcases mem_iUnion₂.mp (hcov hq) with ⟨q', hq's, hqq'⟩
    have hρq' : ρ ≤ ρ_of q' := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hq's)
    have h1 := hρ_spec q' (hsΓ hq's) z (mem_closedBall.mpr (by linarith [dist_triangle z q q', mem_closedBall.mp hz, mem_ball.mp hqq']))
    have h2 := hρ_spec q' (hsΓ hq's) q (mem_closedBall.mpr (by linarith [mem_ball.mp hqq', hρ_pos q']))
    calc ‖fderiv ℝ V z - fderiv ℝ V q‖
        = ‖(fderiv ℝ V z - fderiv ℝ V q') - (fderiv ℝ V q - fderiv ℝ V q')‖ := by abel_nf
      _ ≤ ‖fderiv ℝ V z - fderiv ℝ V q'‖ + ‖fderiv ℝ V q - fderiv ℝ V q'‖ := norm_sub_le _ _
      _ ≤ η / 2 + η / 2 := add_le_add h1 h2
      _ = η := by ring
  -- Bound ‖M_of x₀ s‖ ≤ C_M on [-T, T]
  have hM₀_cont : ContinuousOn (M_of x₀) (Icc (-T) T) :=
    fun s hs => (hM₀ode s hs).continuousAt.continuousWithinAt
  obtain ⟨CM_val, hCM_val⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn hM₀_cont
  let C_M : ℝ := max CM_val 0 + 1
  have hCM_pos : 0 < C_M := by positivity
  -- Choose η so that η * C_M * ((T + 1) * exp (K * T)) < ε / 2 AND η ≤ 1
  let η : ℝ := min 1 (ε / (4 * C_M * ((T + 1) * Real.exp (K * T))))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨ρ, hρ, hfd_close⟩ := hfd_unif η hη
  -- Continuity of t ↦ M_of x₀ t at t₀
  obtain ⟨δ_t, hδ_t, hclose_t⟩ := Metric.continuousAt_iff.mp (hM₀ode t₀ ht₀).continuousAt (ε / 2) (by linarith)
  let δ : ℝ := min δ_t (min δ_lip (ρ / Real.exp (L * T)))
  have hδ : 0 < δ := lt_min hδ_t (lt_min hδ_lip (by positivity))
  refine ⟨δ, hδ, fun ⟨t, x⟩ ⟨ht, hx⟩ hdist => ?_⟩
  have ht_dist : dist t t₀ < δ_t := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
  have hx_dist : dist x x₀ < min δ_lip (ρ / Real.exp (L * T)) :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
  have hx_ball : x ∈ ball x₀ δ_lip := mem_ball.mpr (lt_of_lt_of_le hx_dist (min_le_left _ _))
  obtain ⟨hMx0, hMxode, hMxeq⟩ := hM_spec x hx
  -- Gronwall on D(s) = M_of x s - M_of x₀ s
  let D : ℝ → (E →L[ℝ] E) := fun s => M_of x s - M_of x₀ s
  let D' : ℝ → (E →L[ℝ] E) := fun s =>
    (fderiv ℝ V (Φ s x)).comp (M_of x s) - (fderiv ℝ V (Φ s x₀)).comp (M_of x₀ s)
  have hD_deriv : ∀ s ∈ Icc (-T) T, HasDerivAt D (D' s) s := fun s hs => (hMxode s hs).sub (hM₀ode s hs)
  have hD_cont : ContinuousOn D (Icc (-T) T) := fun s hs => (hD_deriv s hs).continuousAt.continuousWithinAt
  have hD0 : ‖D 0‖ ≤ 0 := by simp [D, hMx0, hM₀0]
  have hD_bd : ∀ s ∈ Icc (-T) T, ‖D' s‖ ≤ K * ‖D s‖ + η * C_M := by
    intro s hs
    have hdx_ρ : ‖Φ s x - Φ s x₀‖ ≤ ρ := by
      have h1 := hlip_flow x hx_ball s hs
      have h2 : ‖x - x₀‖ ≤ ρ / Real.exp (L * T) := by
        rw [← dist_eq_norm]; exact (lt_of_lt_of_le hx_dist (min_le_right _ _)).le
      have hexp : Real.exp (L * |s|) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hL)
      calc ‖Φ s x - Φ s x₀‖ ≤ Real.exp (L * |s|) * ‖x - x₀‖ := h1
        _ ≤ Real.exp (L * T) * (ρ / Real.exp (L * T)) := mul_le_mul hexp h2 (norm_nonneg _) (Real.exp_pos _).le
        _ = ρ := mul_div_cancel₀ ρ (ne_of_gt (Real.exp_pos _))
    have hfd_diff : ‖fderiv ℝ V (Φ s x) - fderiv ℝ V (Φ s x₀)‖ ≤ η :=
      hfd_close (Φ s x₀) ⟨s, hs, rfl⟩ (Φ s x) (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hdx_ρ))
    have hfd_x_le : ‖fderiv ℝ V (Φ s x)‖ ≤ K := by
      have h0 : ‖fderiv ℝ V (Φ s x₀)‖ ≤ max K_val 0 := (hK_val _ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
      have hη1 : η ≤ 1 := min_le_left _ _
      linarith [norm_sub_norm_le (fderiv ℝ V (Φ s x)) (fderiv ℝ V (Φ s x₀))]
    have hM₀_le : ‖M_of x₀ s‖ ≤ C_M := by
      have h1 : ‖M_of x₀ s‖ ≤ max CM_val 0 := (hCM_val s hs).trans (le_max_left CM_val 0)
      linarith
    have hsplit : D' s = (fderiv ℝ V (Φ s x)).comp (D s) +
        (fderiv ℝ V (Φ s x) - fderiv ℝ V (Φ s x₀)).comp (M_of x₀ s) := by
      ext v
      change (fderiv ℝ V (Φ s x)) (M_of x s v) - (fderiv ℝ V (Φ s x₀)) (M_of x₀ s v) =
        (fderiv ℝ V (Φ s x)) (M_of x s v - M_of x₀ s v) +
        ((fderiv ℝ V (Φ s x)) (M_of x₀ s v) - (fderiv ℝ V (Φ s x₀)) (M_of x₀ s v))
      rw [map_sub]; abel
    rw [hsplit]
    calc ‖(fderiv ℝ V (Φ s x)).comp (D s) +
            (fderiv ℝ V (Φ s x) - fderiv ℝ V (Φ s x₀)).comp (M_of x₀ s)‖
        ≤ ‖(fderiv ℝ V (Φ s x)).comp (D s)‖ +
          ‖(fderiv ℝ V (Φ s x) - fderiv ℝ V (Φ s x₀)).comp (M_of x₀ s)‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ V (Φ s x)‖ * ‖D s‖ +
          ‖fderiv ℝ V (Φ s x) - fderiv ℝ V (Φ s x₀)‖ * ‖M_of x₀ s‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ K * ‖D s‖ + η * C_M :=
          add_le_add (mul_le_mul_of_nonneg_right hfd_x_le (norm_nonneg _))
            (mul_le_mul hfd_diff hM₀_le (norm_nonneg _) hη.le)
  have hgron := norm_le_gronwall_abs hT hD_cont hD_deriv hD0 hD_bd t ht
  -- Bound gronwallBound 0 K (η * C_M) |t| < ε / 2
  have hgb_lt : ‖M_of x t - M_of x₀ t‖ < ε / 2 := by
    have hgb : gronwallBound 0 K (η * C_M) |t| ≤ (η * C_M) * ((T + 1) * Real.exp (K * T)) := by
      unfold gronwallBound
      rw [if_neg (ne_of_gt hK_pos), zero_mul, zero_add]
      have hexp_sub : Real.exp (K * |t|) - 1 ≤ K * |t| * Real.exp (K * |t|) := by
        have h1 : 1 - Real.exp (-(K * |t|)) ≤ K * |t| := by
          have := Real.add_one_le_exp (-(K * |t|)); linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (K * |t|)).le
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      have hdiv : (Real.exp (K * |t|) - 1) / K ≤ |t| * Real.exp (K * |t|) := by
        rw [div_le_iff₀ hK_pos]; linarith
      have hexp_le : Real.exp (K * |t|) ≤ Real.exp (K * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr ht) hK_pos.le)
      have hmul_le : |t| * Real.exp (K * |t|) ≤ (T + 1) * Real.exp (K * T) :=
        mul_le_mul (by linarith [abs_le.mpr ht]) hexp_le (Real.exp_pos _).le (by linarith)
      calc (η * C_M) / K * (Real.exp (K * |t|) - 1)
          = (η * C_M) * ((Real.exp (K * |t|) - 1) / K) := by ring
        _ ≤ (η * C_M) * ((T + 1) * Real.exp (K * T)) :=
            mul_le_mul_of_nonneg_left (hdiv.trans hmul_le) (by positivity)
    have hη_le : η ≤ ε / (4 * C_M * ((T + 1) * Real.exp (K * T))) := min_le_right _ _
    have hprod : (η * C_M) * ((T + 1) * Real.exp (K * T)) ≤ ε / 4 := by
      calc (η * C_M) * ((T + 1) * Real.exp (K * T))
          = η * (C_M * ((T + 1) * Real.exp (K * T))) := by ring
        _ ≤ (ε / (4 * C_M * ((T + 1) * Real.exp (K * T)))) * (C_M * ((T + 1) * Real.exp (K * T))) :=
            mul_le_mul_of_nonneg_right hη_le (by positivity)
        _ = ε / 4 := by field_simp
    linarith [hgron.trans hgb]
  rw [hMxeq t ht, hM₀eq t₀ ht₀]
  have htri : dist (M_of x t) (M_of x₀ t₀) ≤ dist (M_of x t) (M_of x₀ t) + dist (M_of x₀ t) (M_of x₀ t₀) :=
    dist_triangle _ _ _
  have h1 : dist (M_of x t) (M_of x₀ t) < ε / 2 := by rw [dist_eq_norm]; exact hgb_lt
  have h2 : dist (M_of x₀ t) (M_of x₀ t₀) < ε / 2 := hclose_t ht_dist
  linarith

/-- Joint Fréchet derivative of `Function.uncurry Φ` at `(t₀, x₀) ∈ Ioo (-T) T ×ˢ U`. -/
lemma hasFDerivAt_flow_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ 1 V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (-T) T) {x₀ : E} (hx₀ : x₀ ∈ U) :
    HasFDerivAt (Function.uncurry Φ)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (Φ t₀ x₀))).coprod (fderiv ℝ (Φ t₀) x₀))
      (t₀, x₀) := by
  -- Use MVT in the x-variable + derivative in the t-variable!
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hfd_cont : ContinuousOn (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (Icc (-T) T ×ˢ U) :=
    continuousOn_fderiv_flow hW hU hV hT hΦ0 hΦ_ode
  have hfd_at : ContinuousAt (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (t₀, x₀) :=
    hfd_cont.continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod hU).mem_nhds (show (t₀, x₀) ∈ Ioo (-T) T ×ˢ U from ⟨ht₀, hx₀⟩))
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
  obtain ⟨δ₁, hδ₁, hfd_close⟩ := Metric.continuousAt_iff.mp hfd_at (ε / 2) (by linarith)
  have ht_deriv := (hΦ_ode x₀ hx₀ t₀ (Ioo_subset_Icc_self ht₀)).2.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at ht_deriv
  obtain ⟨δ₂, hδ₂, ht_close⟩ := Metric.eventually_nhds_iff.mp (ht_deriv (by linarith : 0 < ε / 2))
  obtain ⟨δ₃, hδ₃, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let δ : ℝ := min (min δ₁ δ₂) (min δ₃ (min (t₀ + T) (T - t₀)))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ (lt_min (by linarith [ht₀.1]) (by linarith [ht₀.2])))
  filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : E)) hδ] with ⟨dt, dx⟩ hdd
  have hdd_lt : max ‖dt‖ ‖dx‖ < δ := by
    have := mem_ball.mp hdd
    simpa [Prod.dist_eq, dist_eq_norm] using this
  have hdt_lt : ‖dt‖ < δ := lt_of_le_of_lt (le_max_left _ _) hdd_lt
  have hdx_lt : ‖dx‖ < δ := lt_of_le_of_lt (le_max_right _ _) hdd_lt
  have hdt_mem : t₀ + dt ∈ Icc (-T) T := by
    have h1 : |dt| < min (t₀ + T) (T - t₀) := by
      simpa [Real.norm_eq_abs] using lt_of_lt_of_le hdt_lt ((min_le_right _ _).trans (min_le_right _ _))
    have ⟨ha, hb⟩ := abs_lt.mp h1
    exact ⟨by linarith [min_le_left (t₀ + T) (T - t₀)], by linarith [min_le_right (t₀ + T) (T - t₀)]⟩
  have hseg_U : ∀ y ∈ closedBall x₀ ‖dx‖, y ∈ U := fun y hy =>
    hballU (lt_of_le_of_lt (mem_closedBall.mp hy)
      (lt_of_lt_of_le hdx_lt ((min_le_right _ _).trans (min_le_left _ _))))
  -- Split: Φ (t₀ + dt) (x₀ + dx) - Φ t₀ x₀ - dt • V (Φ t₀ x₀) - fderiv (Φ t₀) x₀ dx
  --   = [Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv (Φ t₀) x₀ dx]
  --   + [Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀)]
  have hpart1 : ‖Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv ℝ (Φ t₀) x₀ dx‖ ≤ (ε / 2) * ‖dx‖ := by
    let g : E → E := fun y => Φ (t₀ + dt) y - fderiv ℝ (Φ t₀) x₀ y
    have hdiff_y : ∀ y ∈ closedBall x₀ ‖dx‖,
        HasFDerivAt g (fderiv ℝ (Φ (t₀ + dt)) y - fderiv ℝ (Φ t₀) x₀) y := by
      intro y hy
      have hyU : y ∈ U := hseg_U y hy
      have hB : ContinuousOn (fun s => fderiv ℝ V (Φ s y)) (Icc (-T) T) :=
        (hV.continuousOn_fderiv_of_isOpen hW le_rfl).comp
          (fun s hs => (hΦ_ode y hyU s hs).2.continuousAt.continuousWithinAt)
          (fun s hs => (hΦ_ode y hyU s hs).1)
      obtain ⟨M, hM0, hMode⟩ := exists_linear_ode_sol hT hB
      have hfd := hasFDerivAt_flow hW hU hV hT hΦ0 hΦ_ode hyU hM0 hMode (t₀ + dt) hdt_mem
      rw [← hfd.fderiv] at hfd
      exact hfd.sub (fderiv ℝ (Φ t₀) x₀).hasFDerivAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := g) (f' := fun y => fderiv ℝ (Φ (t₀ + dt)) y - fderiv ℝ (Φ t₀) x₀)
      (fun y hy => (hdiff_y y hy).hasFDerivWithinAt)
      (fun y hy => by
        have hdist_p : dist (t₀ + dt, y) (t₀, x₀) < δ₁ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, add_sub_cancel_left]
            have h1 : |dt| < δ := by simpa [Real.norm_eq_abs] using hdt_lt
            exact lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _))
          · exact lt_of_le_of_lt (mem_closedBall.mp hy)
              (lt_of_lt_of_le hdx_lt ((min_le_left _ _).trans (min_le_left _ _)))
        have := (hfd_close hdist_p).le
        simpa [dist_eq_norm] using this)
      (convex_closedBall x₀ ‖dx‖)
      (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]))
    simpa [g, map_sub, add_sub_cancel_left, sub_sub_sub_comm] using hmvt
  have hpart2 : ‖Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀)‖ ≤ (ε / 2) * ‖dt‖ := by
    have hdt_δ₂ : dist dt 0 < δ₂ := by
      rw [dist_zero_right]
      exact lt_of_lt_of_le hdt_lt ((min_le_left _ _).trans (min_le_right _ _))
    simpa [ContinuousLinearMap.smulRight_apply] using ht_close hdt_δ₂
  have hnorm_prod : ‖(dt, dx)‖ = max ‖dt‖ ‖dx‖ := Prod.norm_def (dt, dx)
  have hsplit : Function.uncurry Φ ((t₀, x₀) + (dt, dx)) - Function.uncurry Φ (t₀, x₀) -
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (Φ t₀ x₀))).coprod (fderiv ℝ (Φ t₀) x₀)) (dt, dx) =
      (Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv ℝ (Φ t₀) x₀ dx) +
      (Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀)) := by
    change Φ (t₀ + dt) (x₀ + dx) - Φ t₀ x₀ - (dt • V (Φ t₀ x₀) + (fderiv ℝ (Φ t₀) x₀) dx) =
      (Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv ℝ (Φ t₀) x₀ dx) +
      (Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀))
    abel
  rw [hsplit]
  calc ‖(Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv ℝ (Φ t₀) x₀ dx) +
          (Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀))‖
      ≤ ‖Φ (t₀ + dt) (x₀ + dx) - Φ (t₀ + dt) x₀ - fderiv ℝ (Φ t₀) x₀ dx‖ +
        ‖Φ (t₀ + dt) x₀ - Φ t₀ x₀ - dt • V (Φ t₀ x₀)‖ := norm_add_le _ _
    _ ≤ (ε / 2) * ‖dx‖ + (ε / 2) * ‖dt‖ := add_le_add hpart1 hpart2
    _ ≤ (ε / 2) * max ‖dt‖ ‖dx‖ + (ε / 2) * max ‖dt‖ ‖dx‖ := by
        gcongr
        · exact le_max_right _ _
        · exact le_max_left _ _
    _ = ε * ‖(dt, dx)‖ := by rw [hnorm_prod]; ring

/-- Universe-polymorphic inductive `C^k` regularity of a local ODE flow (both in time and space!),
bootstrapped via the augmented autonomous ODE `(V(x), DV(x) ∘ A)` on `E × (E →L[ℝ] E)`. -/
theorem contDiffOn_flow_uncurry_nat.{u} (k : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {V : E → E} {W U : Set E} (_hW : IsOpen W) (_hU : IsOpen U)
      (_hV : ContDiffOn ℝ (max 1 k : ℕ) V W)
      {T : ℝ} (_hT : 0 ≤ T) {Φ : ℝ → E → E}
      (_hΦ0 : ∀ x ∈ U, Φ 0 x = x)
      (_hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t),
      ContDiffOn ℝ k (Function.uncurry Φ) (Ioo (-T) T ×ˢ U) := by
  induction k with
  | zero =>
    intro E _ _ _ V W U hW hU hV T hT Φ hΦ0 hΦ_ode
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_flow_uncurry hW hU (by simpa using hV) hT hΦ0 hΦ_ode).mono
      (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  | succ k ih =>
    intro E _ _ _ V W U hW hU hV T hT Φ hΦ0 hΦ_ode
    have hV1 : ContDiffOn ℝ 1 V W :=
      hV.of_le (by exact_mod_cast le_max_left 1 (k + 1))
    have hopen : IsOpen (Ioo (-T) T ×ˢ U) := isOpen_Ioo.prod hU
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hopen]
    have hfd_eq : ∀ p ∈ Ioo (-T) T ×ˢ U,
        HasFDerivAt (Function.uncurry Φ)
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (Φ p.1 p.2))).coprod
            (fderiv ℝ (Φ p.1) p.2)) p :=
      fun p hp => hasFDerivAt_flow_uncurry hW hU hV1 hT hΦ0 hΦ_ode hp.1 hp.2
    refine ⟨fun p hp => (hfd_eq p hp).differentiableAt.differentiableWithinAt, fun hk => by simp at hk, ?_⟩
    -- Express fderiv (uncurry Φ) on Ioo (-T) T ×ˢ U in terms of V ∘ uncurry Φ and (t, x) ↦ fderiv (Φ t) x
    have hcongr : Set.EqOn (fderiv ℝ (Function.uncurry Φ))
        (fun p : ℝ × E =>
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (V (Φ p.1 p.2))).coprod
            (fderiv ℝ (Φ p.1) p.2)) (Ioo (-T) T ×ˢ U) :=
      fun p hp => (hfd_eq p hp).fderiv
    refine ContDiffOn.congr ?_ hcongr
    -- Show both pieces are ContDiffOn ℝ k on Ioo (-T) T ×ˢ U!
    have hΦ_k : ContDiffOn ℝ k (Function.uncurry Φ) (Ioo (-T) T ×ˢ U) :=
      ih hW hU (hV.of_le (by exact_mod_cast max_le_max_left 1 (Nat.le_succ k))) hT hΦ0 hΦ_ode
    have hV_k : ContDiffOn ℝ k V W :=
      hV.of_le (by exact_mod_cast le_trans (Nat.le_succ k) (le_max_right 1 (k + 1)))
    have hVΦ_k : ContDiffOn ℝ k (fun p : ℝ × E => V (Φ p.1 p.2)) (Ioo (-T) T ×ˢ U) :=
      hV_k.comp hΦ_k fun p hp => (hΦ_ode p.2 hp.2 p.1 (Ioo_subset_Icc_self hp.1)).1
    have hM_k : ContDiffOn ℝ k (fun p : ℝ × E => fderiv ℝ (Φ p.1) p.2) (Ioo (-T) T ×ˢ U) := by
      cases k with
      | zero =>
        rw [Nat.cast_zero, contDiffOn_zero]
        exact (continuousOn_fderiv_flow hW hU hV1 hT hΦ0 hΦ_ode).mono
          (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
      | succ k' =>
        -- Apply IH at k' + 1 to the augmented autonomous ODE on E × (E →L[ℝ] E)!
        let V_aug : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
          fun q => (V q.1, (fderiv ℝ V q.1).comp q.2)
        -- Choose canonical variational flow M_of x for each x ∈ U
        have hex_M : ∀ x : E, ∃ M : ℝ → (E →L[ℝ] E),
            x ∈ U → M 0 = ContinuousLinearMap.id ℝ E ∧
              (∀ t ∈ Icc (-T) T, HasDerivAt M ((fderiv ℝ V (Φ t x)).comp (M t)) t) ∧
              (∀ t ∈ Icc (-T) T, fderiv ℝ (Φ t) x = M t) := by
          intro x
          by_cases hx : x ∈ U
          · have hB : ContinuousOn (fun t => fderiv ℝ V (Φ t x)) (Icc (-T) T) :=
              (hV1.continuousOn_fderiv_of_isOpen hW le_rfl).comp
                (fun t ht => (hΦ_ode x hx t ht).2.continuousAt.continuousWithinAt)
                (fun t ht => (hΦ_ode x hx t ht).1)
            obtain ⟨M, hM0, hMode⟩ := exists_linear_ode_sol hT hB
            exact ⟨M, fun _ => ⟨hM0, hMode, fun t ht =>
              (hasFDerivAt_flow hW hU hV1 hT hΦ0 hΦ_ode hx hM0 hMode t ht).fderiv⟩⟩
          · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
        choose M_of hM_spec using hex_M
        let Φ_aug : ℝ → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
          fun t q => (Φ t q.1, (M_of q.1 t).comp q.2)
        have hV_aug_cd : ContDiffOn ℝ (max 1 (k' + 1) : ℕ) V_aug (W ×ˢ Set.univ) := by
          have hmax : (max 1 (k' + 1) : ℕ) = k' + 1 := max_eq_right (Nat.succ_pos k')
          rw [hmax]
          have hV_succ : ContDiffOn ℝ (((k' + 1 : ℕ) : WithTop ℕ∞) + 1) V W := by
            have hle : ((k' + 1 : ℕ) + 1 : ℕ) ≤ max 1 (k' + 1 + 1) := le_max_right _ _
            exact hV.of_le (by simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := WithTop ℕ∞)).mpr hle)
          have hfd_cd : ContDiffOn ℝ (k' + 1 : ℕ) (fderiv ℝ V) W :=
            ((contDiffOn_succ_iff_fderiv_of_isOpen hW).mp hV_succ).2.2
          have h1 : ContDiffOn ℝ (k' + 1 : ℕ) (fun q : E × (E →L[ℝ] E) => V q.1) (W ×ˢ Set.univ) :=
            (hV.of_le (by exact_mod_cast le_trans (Nat.le_succ (k' + 1)) (le_max_right 1 (k' + 1 + 1)))).comp
              contDiffOn_fst (fun q hq => hq.1)
          have h2 : ContDiffOn ℝ (k' + 1 : ℕ) (fun q : E × (E →L[ℝ] E) => (fderiv ℝ V q.1).comp q.2) (W ×ˢ Set.univ) :=
            (ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.contDiff.comp_contDiffOn
              ((hfd_cd.comp contDiffOn_fst fun q (hq : q ∈ W ×ˢ (Set.univ : Set (E →L[ℝ] E))) => hq.1).prodMk contDiffOn_snd)
          exact h1.prodMk h2
        have hΦ_aug_cd := ih (hW.prod isOpen_univ) (hU.prod isOpen_univ) hV_aug_cd hT
          (Φ := Φ_aug)
          (fun q hq => by
            simp only [Φ_aug, hΦ0 q.1 hq.1, (hM_spec q.1 hq.1).1, ContinuousLinearMap.id_comp])
          (fun q hq t ht => by
            refine ⟨⟨(hΦ_ode q.1 hq.1 t ht).1, trivial⟩, ?_⟩
            have hd1 := (hΦ_ode q.1 hq.1 t ht).2
            have hd2 : HasDerivAt (fun s => (M_of q.1 s).comp q.2)
                (((fderiv ℝ V (Φ t q.1)).comp (M_of q.1 t)).comp q.2) t := by
              have hclm := ((ContinuousLinearMap.compL ℝ E E E).flip q.2).hasFDerivAt.comp_hasDerivAt t
                ((hM_spec q.1 hq.1).2.1 t ht)
              simpa [Function.comp_def] using hclm
            exact hd1.prodMk hd2)
        -- Restrict to A = id and take .2!
        have hrest : ContDiffOn ℝ (k' + 1 : ℕ)
            (fun p : ℝ × E => (Function.uncurry Φ_aug (p.1, (p.2, ContinuousLinearMap.id ℝ E))).2)
            (Ioo (-T) T ×ˢ U) := by
          have hin : ContDiffOn ℝ (k' + 1 : ℕ)
              (fun p : ℝ × E => (p.1, (p.2, ContinuousLinearMap.id ℝ E))) (Ioo (-T) T ×ˢ U) :=
            contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)
          exact contDiff_snd.comp_contDiffOn (hΦ_aug_cd.comp hin fun p hp => ⟨hp.1, hp.2, trivial⟩)
        refine hrest.congr fun p hp => ?_
        simp only [Function.uncurry, Φ_aug, ContinuousLinearMap.comp_id]
        exact (hM_spec p.2 hp.2).2.2 p.1 (Ioo_subset_Icc_self hp.1)
    -- Combine hVΦ_k and hM_k via bounded linear maps smulRight and coprod!
    let L_smul : E →L[ℝ] (ℝ →L[ℝ] E) :=
      LinearMap.mkContinuous
        { toFun := fun v => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
          map_add' := fun v₁ v₂ => by ext; simp [smul_add]
          map_smul' := fun c v => by ext; simp [smul_comm] }
        1 fun v => by
          rw [one_mul]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun t => ?_
          change ‖t • v‖ ≤ ‖v‖ * ‖t‖
          rw [norm_smul, mul_comm]
    let L_coprod : ((ℝ →L[ℝ] E) × (E →L[ℝ] E)) →L[ℝ] (ℝ × E →L[ℝ] E) :=
      LinearMap.mkContinuous
        { toFun := fun pair => pair.1.coprod pair.2
          map_add' := fun a b => by ext p <;> simp
          map_smul' := fun c a => by ext p <;> simp }
        2 fun pair => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨t, x⟩ => ?_
          simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coprod_apply]
          calc ‖pair.1 t + pair.2 x‖ ≤ ‖pair.1 t‖ + ‖pair.2 x‖ := norm_add_le _ _
            _ ≤ ‖pair.1‖ * ‖t‖ + ‖pair.2‖ * ‖x‖ :=
                add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            _ ≤ ‖pair‖ * ‖(t, x)‖ + ‖pair‖ * ‖(t, x)‖ := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_left _ _
                · exact le_max_right _ _
                · exact le_max_right _ _
            _ = 2 * ‖pair‖ * ‖(t, x)‖ := by ring
    have h1 : ContDiffOn ℝ k (fun p : ℝ × E => L_smul (V (Φ p.1 p.2))) (Ioo (-T) T ×ˢ U) :=
      L_smul.contDiff.comp_contDiffOn hVΦ_k
    have h2 : ContDiffOn ℝ k (fun p : ℝ × E => L_coprod (L_smul (V (Φ p.1 p.2)), fderiv ℝ (Φ p.1) p.2))
        (Ioo (-T) T ×ˢ U) :=
      L_coprod.contDiff.comp_contDiffOn (h1.prodMk hM_k)
    exact h2

/-- Smooth (`C^∞`) joint regularity of a local flow of a `C^∞` vector field. -/
theorem contDiffOn_flow_uncurry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) :
    ContDiffOn ℝ ∞ (Function.uncurry Φ) (Ioo (-T) T ×ˢ U) := by
  rw [contDiffOn_infty]
  intro k
  exact contDiffOn_flow_uncurry_nat k hW hU (hV.of_le (by simp)) hT hΦ0 hΦ_ode

/-- Spatial `C^∞` regularity of `Φ t` for every `t ∈ Ioo (-T) T`. -/
theorem contDiffOn_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {W U : Set E} (hW : IsOpen W) (hU : IsOpen U) (hV : ContDiffOn ℝ ∞ V W)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E}
    (hΦ0 : ∀ x ∈ U, Φ 0 x = x)
    (hΦ_ode : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t)
    {t : ℝ} (ht : t ∈ Ioo (-T) T) :
    ContDiffOn ℝ ∞ (Φ t) U :=
  (contDiffOn_flow_uncurry hW hU hV hT hΦ0 hΦ_ode).comp
    (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht, hx⟩)

/-! ### 6. Canonical `LocalFlowAlong` for a compact invariant set of a `C^∞` vector field -/

/-- Canonical local flow of a global `C^∞` vector field `V` on `ℝⁿ`, defined at `(t, x)` whenever
a solution exists on `[-|t|, |t|]`. -/
noncomputable def canonicalFlow {n : ℕ} (V : Euc n → Euc n) (t : ℝ) (x : Euc n) : Euc n :=
  open Classical in
  if h : ∃ γ : ℝ → Euc n, γ 0 = x ∧ ∀ s ∈ Icc (-|t|) |t|, HasDerivAt γ (V (γ s)) s
  then (Classical.choose h) t
  else x

lemma canonicalFlow_eq_of_sol {n : ℕ} {V : Euc n → Euc n} (hV : ContDiff ℝ 1 V)
    {T : ℝ} (hT : 0 ≤ T) {γ : ℝ → Euc n}
    (hode : ∀ s ∈ Icc (-T) T, HasDerivAt γ (V (γ s)) s)
    {t : ℝ} (ht : t ∈ Icc (-T) T) :
    canonicalFlow V t (γ 0) = γ t := by
  have hsub : Icc (-|t|) |t| ⊆ Icc (-T) T := by
    have hab : |t| ≤ T := abs_le.mpr ht
    exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hex : ∃ η : ℝ → Euc n, η 0 = γ 0 ∧ ∀ s ∈ Icc (-|t|) |t|, HasDerivAt η (V (η s)) s :=
    ⟨γ, rfl, fun s hs => hode s (hsub hs)⟩
  unfold canonicalFlow
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  exact ode_unique_Icc isOpen_univ hV.contDiffOn (abs_nonneg t)
    (fun _ _ => trivial) (fun _ _ => trivial)
    hspec.2 (fun s hs => hode s (hsub hs)) hspec.1 t ⟨neg_abs_le t, le_abs_self t⟩

/-- Every compact invariant set `K` of a `C^∞` vector field `V` on `ℝⁿ` admits a canonical
`LocalFlowAlong V M K` whose local flows are jointly `C^∞` on `Ioo (-T) T ×ˢ U` for every `T > 0`. -/
theorem localFlowAlong_of_isInvariantSet {n : ℕ} {V : Euc n → Euc n} (hV : ContDiff ℝ ∞ V)
    {M K : Set (Euc n)} (hK : IsCompact K) (hinv : IsInvariantSet V M K) :
    ∃ Φ : LocalFlowAlong V M K,
      Φ.flow = canonicalFlow V ∧
      ∀ T : ℝ, 0 < T → ∃ U : Set (Euc n), IsOpen U ∧ K ⊆ U ∧
        ContDiffOn ℝ ∞ (Function.uncurry Φ.flow) (Ioo (-T) T ×ˢ U) := by
  have hV1 : ContDiff ℝ 1 V := hV.of_le (by simp)
  -- For each p ∈ K, canonicalFlow V · p agrees with the invariant trajectory through p!
  have hK_eq : ∀ p ∈ K, ∃ γ : ℝ → Euc n, γ 0 = p ∧
      (∀ t : ℝ, γ t ∈ K ∧ HasDerivAt γ (V (γ t)) t) ∧
      (∀ t : ℝ, canonicalFlow V t p = γ t) := by
    intro p hp
    obtain ⟨γ, hγ0, hγ⟩ := hinv.2 p hp
    refine ⟨γ, hγ0, hγ, fun t => ?_⟩
    rw [← hγ0]
    exact canonicalFlow_eq_of_sol hV1 (abs_nonneg t) (fun s _ => (hγ s).2)
      ⟨neg_abs_le t, le_abs_self t⟩
  -- For any T > 0, exists_flow_on_compact on [-(T + 1), T + 1] gives open U ⊇ K where
  -- canonicalFlow agrees with Φ_T on [-(T + 1), T + 1] × U!
  have hloc : ∀ T : ℝ, 0 < T → ∃ U : Set (Euc n), IsOpen U ∧ K ⊆ U ∧
      (∀ x ∈ U, canonicalFlow V 0 x = x) ∧
      (∀ x ∈ U, ∀ t ∈ Icc (-T) T, HasDerivAt (fun τ => canonicalFlow V τ x) (V (canonicalFlow V t x)) t) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (canonicalFlow V)) (Ioo (-(T + 1)) (T + 1) ×ˢ U) := by
    intro T hT
    obtain ⟨U, Φ_T, hU_open, hKU, _, hΦ0, hΦ_ode⟩ :=
      exists_flow_on_compact isOpen_univ hV1.contDiffOn hK (subset_univ K) (by linarith : 0 ≤ T + 1)
        (fun p hp => by
          obtain ⟨γ, hγ0, hγ, _⟩ := hK_eq p hp
          exact ⟨γ, hγ0, fun t _ => ⟨trivial, (hγ t).2⟩⟩)
    have hagree : ∀ x ∈ U, ∀ t ∈ Icc (-(T + 1)) (T + 1), canonicalFlow V t x = Φ_T t x := by
      intro x hx t ht
      conv_lhs => rw [← hΦ0 x hx]
      exact canonicalFlow_eq_of_sol hV1 (by linarith : 0 ≤ T + 1)
        (fun s hs => (hΦ_ode x hx s hs).2) ht
    have hcd := contDiffOn_flow_uncurry isOpen_univ hU_open hV.contDiffOn (by linarith : 0 ≤ T + 1) hΦ0 hΦ_ode
    have hcd' : ContDiffOn ℝ ∞ (Function.uncurry (canonicalFlow V)) (Ioo (-(T + 1)) (T + 1) ×ˢ U) :=
      hcd.congr fun p hp => hagree p.2 hp.2 p.1 (Ioo_subset_Icc_self hp.1)
    refine ⟨U, hU_open, hKU, fun x hx => ?_, fun x hx t ht => ?_, hcd'⟩
    · rw [hagree x hx 0 ⟨by linarith, by linarith⟩, hΦ0 x hx]
    · have ht_in : t ∈ Ioo (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h1 := (hΦ_ode x hx t (Ioo_subset_Icc_self ht_in)).2
      rw [hagree x hx t (Ioo_subset_Icc_self ht_in)]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_in.1 ht_in.2] with s hs
      exact hagree x hx s (Ioo_subset_Icc_self hs)
  let Φ : LocalFlowAlong V M K :=
    { flow := canonicalFlow V
      mem_inv := fun t p hp => by
        obtain ⟨γ, _, hγ, heq⟩ := hK_eq p hp
        rw [heq t]; exact (hγ t).1
      flow_zero := fun p hp => by
        obtain ⟨γ, hγ0, _, heq⟩ := hK_eq p hp
        rw [heq 0, hγ0]
      flow_add := fun s t p hp => by
        obtain ⟨γ, _, hγ, heq⟩ := hK_eq p hp
        rw [heq (s + t), heq t]
        have hshift_all : ∀ u ∈ Icc (-|s|) |s|, HasDerivAt (fun v => γ (v + t)) (V (γ (u + t))) u :=
          fun u _ => by simpa [Function.comp_def] using (hγ (u + t)).2.scomp u ((hasDerivAt_id u).add_const t)
        have hq := canonicalFlow_eq_of_sol hV1 (abs_nonneg s) hshift_all ⟨neg_abs_le s, le_abs_self s⟩
        simpa [zero_add] using hq.symm
      is_traj := fun p hp t => by
        obtain ⟨γ, _, hγ, heq⟩ := hK_eq p hp
        have hfun : (fun τ => canonicalFlow V τ p) = γ := funext heq
        rw [hfun, heq t]; exact (hγ t).2
      local_ode := fun T hT => by
        obtain ⟨U, hU_open, hKU, h0, hode, hcd⟩ := hloc T hT
        refine ⟨U, hU_open, hKU, h0, hode, fun t ht => ?_⟩
        have ht_in : t ∈ Ioo (-(T + 1)) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hcd_t : ContDiffOn ℝ ∞ (canonicalFlow V t) U :=
          hcd.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨ht_in, hx⟩)
        exact hcd_t.differentiableOn (by simp) }
  refine ⟨Φ, rfl, fun T hT => ?_⟩
  obtain ⟨U, hU_open, hKU, _, _, hcd⟩ := hloc T hT
  exact ⟨U, hU_open, hKU, hcd.mono (Set.prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) Subset.rfl)⟩

end AttractingTori.Proofs.ODEFlows
