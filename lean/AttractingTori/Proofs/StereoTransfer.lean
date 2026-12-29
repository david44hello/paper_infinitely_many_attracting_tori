-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.HopfPoly
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.FlowTransfer
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.StereoTransfer

open scoped ContDiff Topology RealInnerProductSpace
open Set Metric Filter AttractingTori
open AttractingTori.Proofs.HopfPoly AttractingTori.Proofs.ODEFlows AttractingTori.Proofs.FlowTransfer

/-!
# Section 6b: Stereographic transfer from `S³` (`hopfPolyField`) to `ℝ³` (`stereoPolyField`)

We prove that the stereographic projection `stereo : S³ \ {(1,0,0,0)} → ℝ³` and its inverse
`invStereo : ℝ³ → S³ \ {(1,0,0,0)}` (from `HopfPoly.lean`) satisfy:
1. `stereo_invStereo` and `invStereo_stereo`: exact mutual inverses between `ℝ³` and `S³ \ {N}`.
2. `stereoPolyField_eq_mul_pullback`: for any `Q : PolyVectorField 4` tangent to `S³`,
   `(stereoPolyField Q).eval u = stereoMult Q u • stereoPullback Q u`, where
   `stereoPullback Q u := fderiv ℝ stereo (invStereo u) (Q.eval (invStereo u))` is `C^∞` and
   exactly conjugate to `Q` via `invStereo`, and `stereoMult Q u = 2 * (1 + ‖u‖²)^(maxDeg4 Q) / (1 + ‖u‖²) > 0`
   is strictly positive and `C^∞` on `ℝ³`.
3. `stereoTorus`: pulls back any `EmbeddedTorus ∞ 2 4 (unitSphere 4)` avoiding `{x₀ = 1}` to an
   `EmbeddedTorus ∞ 2 3 Set.univ`, preserving pairwise disjointness, compactness, Hausdorff
   convergence, `IsInvariantSet`, `SmoothlyConjToDiophantineFlow` (for `stereoPullback`), and
   `∀ j ≥ 1, IsAbsJNormallyAttracting` (for both `stereoPullback` and `stereoPolyField Q`!).
-/

/-! ### 1. Stereographic projection `stereo` and exact inverse identities -/

/-- Stereographic projection from `(1, 0, 0, 0) ∈ S³` to `ℝ³`:
`stereo(x₀, x₁, x₂, x₃) = (x₁ / (1 - x₀), x₂ / (1 - x₀), x₃ / (1 - x₀))`. -/
noncomputable def stereo (x : Euc 4) : Euc 3 :=
  WithLp.toLp 2 ![x.ofLp 1 / (1 - x.ofLp 0), x.ofLp 2 / (1 - x.ofLp 0), x.ofLp 3 / (1 - x.ofLp 0)]

/-- Open domain `{x ∈ ℝ⁴ | x₀ < 1}` of `stereo`. -/
def stereoDomain : Set (Euc 4) := {x | x.ofLp 0 < 1}

lemma isOpen_stereoDomain : IsOpen stereoDomain :=
  isOpen_lt (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).continuous continuous_const

lemma invStereo_mem_stereoDomain (u : Euc 3) : invStereo u ∈ stereoDomain := by
  change (invStereo u).ofLp 0 < 1
  simp only [invStereo, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  set S : ℝ := 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2
  have hS : 0 < S := by positivity
  rw [div_lt_one hS]
  dsimp only [S]; linarith

lemma stereo_invStereo (u : Euc 3) : stereo (invStereo u) = u := by
  set u1 := u.ofLp 0; set u2 := u.ofLp 1; set u3 := u.ofLp 2
  set S : ℝ := 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  have hS : 0 < S := by positivity
  have hSne : S ≠ 0 := ne_of_gt hS
  have h1m : 1 - (invStereo u).ofLp 0 = 2 / S := by
    simp only [invStereo, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    field_simp [hSne]; dsimp only [S]; ring
  ext i
  fin_cases i
  · change (invStereo u).ofLp 1 / (1 - (invStereo u).ofLp 0) = u1
    rw [h1m]
    simp only [invStereo, WithLp.ofLp_toLp, Matrix.cons_val_one]
    change 2 * u1 / S / (2 / S) = u1
    field_simp [hSne]
  · change (invStereo u).ofLp 2 / (1 - (invStereo u).ofLp 0) = u2
    rw [h1m]
    simp only [invStereo, WithLp.ofLp_toLp, Matrix.cons_val_two]
    change 2 * u2 / S / (2 / S) = u2
    field_simp [hSne]
  · change (invStereo u).ofLp 3 / (1 - (invStereo u).ofLp 0) = u3
    rw [h1m]
    simp only [invStereo, WithLp.ofLp_toLp, Matrix.cons_val]
    change 2 * u3 / S / (2 / S) = u3
    field_simp [hSne]

lemma invStereo_stereo {x : Euc 4} (hx : x ∈ unitSphere 4) (hdom : x ∈ stereoDomain) :
    invStereo (stereo x) = x := by
  have hnorm : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 = 1 := by
    have h1 : ‖x‖ = 1 := hx
    have h2 : ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    rw [h1] at h2; linarith
  have h1m : 1 - x.ofLp 0 ≠ 0 := ne_of_gt (sub_pos.mpr hdom)
  set d := 1 - x.ofLp 0
  have hS : 1 + (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2 = 2 / d := by
    have hsum : (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 = 1 - (x.ofLp 0) ^ 2 := by linarith
    field_simp [h1m]
    have hrew : d ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2 =
        d ^ 2 + (x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2) := by ring
    rw [hrew, hsum]; dsimp only [d]; ring
  ext i
  fin_cases i
  · change ((x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2 - 1) /
        (1 + (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2) = x.ofLp 0
    rw [hS]
    have hnum : (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2 - 1 = 2 * x.ofLp 0 / d := by
      have h1 : (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2 = 2 / d - 1 := by linarith
      rw [h1]; field_simp [h1m]; dsimp only [d]; ring
    rw [hnum]; field_simp [h1m]
  · change 2 * (x.ofLp 1 / d) / (1 + (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2) = x.ofLp 1
    rw [hS]; field_simp [h1m]
  · change 2 * (x.ofLp 2 / d) / (1 + (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2) = x.ofLp 2
    rw [hS]; field_simp [h1m]
  · change 2 * (x.ofLp 3 / d) / (1 + (x.ofLp 1 / d) ^ 2 + (x.ofLp 2 / d) ^ 2 + (x.ofLp 3 / d) ^ 2) = x.ofLp 3
    rw [hS]; field_simp [h1m]

lemma contDiff_invStereo : ContDiff ℝ ∞ invStereo := by
  have hp0 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hS : ContDiff ℝ ∞ (fun u : Euc 3 => 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) :=
    (((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).add (hp2.pow 2))
  have hSne : ∀ u : Euc 3, 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 ≠ 0 := fun u => by positivity
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun u : Euc 3 => ((u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 - 1) /
      (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2))
    exact (((hp0.pow 2).add (hp1.pow 2)).add (hp2.pow 2) |>.sub contDiff_const).div hS hSne
  · change ContDiff ℝ ∞ (fun u : Euc 3 => 2 * u.ofLp 0 / (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2))
    exact (contDiff_const.mul hp0).div hS hSne
  · change ContDiff ℝ ∞ (fun u : Euc 3 => 2 * u.ofLp 1 / (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2))
    exact (contDiff_const.mul hp1).div hS hSne
  · change ContDiff ℝ ∞ (fun u : Euc 3 => 2 * u.ofLp 2 / (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2))
    exact (contDiff_const.mul hp2).div hS hSne

lemma contDiffOn_stereo : ContDiffOn ℝ ∞ stereo stereoDomain := by
  have hp : ∀ k : Fin 4, ContDiffOn ℝ ∞ (fun x : Euc 4 => x.ofLp k) stereoDomain := fun k =>
    (EuclideanSpace.proj k : Euc 4 →L[ℝ] ℝ).contDiff.contDiffOn
  have hden : ContDiffOn ℝ ∞ (fun x : Euc 4 => 1 - x.ofLp 0) stereoDomain :=
    contDiffOn_const.sub (hp 0)
  have hden_ne : ∀ x ∈ stereoDomain, 1 - x.ofLp 0 ≠ 0 := fun x hx => ne_of_gt (sub_pos.mpr hx)
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · change ContDiffOn ℝ ∞ (fun x : Euc 4 => x.ofLp 1 / (1 - x.ofLp 0)) stereoDomain
    exact (hp 1).div hden hden_ne
  · change ContDiffOn ℝ ∞ (fun x : Euc 4 => x.ofLp 2 / (1 - x.ofLp 0)) stereoDomain
    exact (hp 2).div hden hden_ne
  · change ContDiffOn ℝ ∞ (fun x : Euc 4 => x.ofLp 3 / (1 - x.ofLp 0)) stereoDomain
    exact (hp 3).div hden hden_ne

/-- Explicit formula for `fderiv ℝ stereo (invStereo u) q`:
coordinate `k` equals `(S(u) / 2) * (q_{k+1} + u_k * q_0)`. -/
lemma fderiv_stereo_invStereo (u : Euc 3) (q : Euc 4) (k : Fin 3) :
    (fderiv ℝ stereo (invStereo u) q).ofLp k =
      ((1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) / 2) *
        (q.ofLp k.succ + u.ofLp k * q.ofLp 0) := by
  set x := invStereo u
  have hx : x ∈ stereoDomain := invStereo_mem_stereoDomain u
  have hdiff : DifferentiableAt ℝ stereo x :=
    (contDiffOn_stereo.differentiableOn (by simp) x hx).differentiableAt (isOpen_stereoDomain.mem_nhds hx)
  have hline : HasDerivAt (fun s : ℝ => stereo (x + s • q)) (fderiv ℝ stereo x q) 0 := by
    have hl : HasDerivAt (fun s : ℝ => x + s • q) q 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add x
    simpa [Function.comp_def] using (show HasFDerivAt stereo (fderiv ℝ stereo x) (x + (0 : ℝ) • q) by
      simpa using hdiff.hasFDerivAt).comp_hasDerivAt 0 hl
  have hproj_lhs := (EuclideanSpace.proj k : Euc 3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have h1m_pos : 0 < 1 - x.ofLp 0 := sub_pos.mpr hx
  have h1m_ne : 1 - x.ofLp 0 ≠ 0 := ne_of_gt h1m_pos
  have hnum_d : HasDerivAt (fun s : ℝ => (x + s • q).ofLp k.succ) (q.ofLp k.succ) 0 := by
    have heq : (fun s : ℝ => (x + s • q).ofLp k.succ) = fun s => x.ofLp k.succ + s * q.ofLp k.succ := by
      ext s; simp
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (q.ofLp k.succ)).const_add (x.ofLp k.succ)
  have hden_d : HasDerivAt (fun s : ℝ => 1 - (x + s • q).ofLp 0) (-q.ofLp 0) 0 := by
    have heq : (fun s : ℝ => 1 - (x + s • q).ofLp 0) = fun s => (1 - x.ofLp 0) - s * q.ofLp 0 := by
      ext s; simp; ring
    rw [heq]
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (q.ofLp 0)).const_sub (1 - x.ofLp 0)
    exact h1.congr_deriv (by ring)
  have hdiv_d : HasDerivAt (fun s : ℝ => (x + s • q).ofLp k.succ / (1 - (x + s • q).ofLp 0))
      ((q.ofLp k.succ * (1 - (x + (0 : ℝ) • q).ofLp 0) - (x + (0 : ℝ) • q).ofLp k.succ * (-q.ofLp 0)) /
        (1 - (x + (0 : ℝ) • q).ofLp 0) ^ 2) 0 := by
    have hne0 : 1 - (x + (0 : ℝ) • q).ofLp 0 ≠ 0 := by simp [h1m_ne]
    exact hnum_d.div hden_d hne0
  have hcoord_eq : (⇑(EuclideanSpace.proj k) ∘ fun s : ℝ => stereo (x + s • q)) =
      fun s : ℝ => (x + s • q).ofLp k.succ / (1 - (x + s • q).ofLp 0) := by
    ext s; fin_cases k <;> rfl
  rw [hcoord_eq] at hproj_lhs
  have huniq := hproj_lhs.unique hdiv_d
  have h1m_eq : 1 - x.ofLp 0 = 2 / (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) := by
    simp only [x, invStereo, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    have hS : 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 ≠ 0 := by positivity
    field_simp [hS]; ring
  have hx_k : x.ofLp k.succ / (1 - x.ofLp 0) = u.ofLp k := by
    have := congrArg (fun v : Euc 3 => v.ofLp k) (stereo_invStereo u)
    fin_cases k <;> exact this
  have huniq' : ((fderiv ℝ stereo x) q).ofLp k =
      (q.ofLp k.succ * (1 - (x + (0 : ℝ) • q).ofLp 0) - (x + (0 : ℝ) • q).ofLp k.succ * (-q.ofLp 0)) /
        (1 - (x + (0 : ℝ) • q).ofLp 0) ^ 2 := huniq
  rw [huniq']
  have hS_ne : 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 ≠ 0 := by positivity
  have hxk_eq : x.ofLp k.succ = u.ofLp k * (1 - x.ofLp 0) := by
    rw [← hx_k, div_mul_cancel₀ _ h1m_ne]
  simp only [zero_smul, add_zero]
  rw [hxk_eq, h1m_eq]
  field_simp [hS_ne]
  ring

/-- Stereographic pullback vector field `V_pull u = d(stereo)_{invStereo u}(Q(invStereo u))` on `ℝ³`. -/
noncomputable def stereoPullback (Q : PolyVectorField 4) (u : Euc 3) : Euc 3 :=
  fderiv ℝ stereo (invStereo u) (Q.eval (invStereo u))

/-- Positive `C^∞` stereographic time multiplier `m(u) = 2 * S(u)^(maxDeg4 Q) / S(u) > 0`. -/
noncomputable def stereoMult (Q : PolyVectorField 4) (u : Euc 3) : ℝ :=
  2 * (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) ^ maxDeg4 Q /
    (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2)

lemma stereoMult_pos (Q : PolyVectorField 4) (u : Euc 3) : 0 < stereoMult Q u := by
  unfold stereoMult; positivity

lemma stereoMult_contDiff (Q : PolyVectorField 4) : ContDiff ℝ ∞ (stereoMult Q) := by
  have hp0 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 0) := (EuclideanSpace.proj (0 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 1) := (EuclideanSpace.proj (1 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 2) := (EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hS : ContDiff ℝ ∞ (fun u : Euc 3 => 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) :=
    (((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).add (hp2.pow 2))
  exact (contDiff_const.mul (hS.pow _)).div hS fun u => by positivity

lemma stereoPullback_contDiff (Q : PolyVectorField 4) : ContDiff ℝ ∞ (stereoPullback Q) := by
  have hQ_cd : ContDiff ℝ ∞ (fun u : Euc 3 => Q.eval (invStereo u)) :=
    (ODEFlows.PolyVectorField.contDiff Q).comp contDiff_invStereo
  have hp0 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 0) := (EuclideanSpace.proj (0 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 1) := (EuclideanSpace.proj (1 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp 2) := (EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff
  have hS : ContDiff ℝ ∞ (fun u : Euc 3 => (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) / 2) :=
    ((((contDiff_const.add (hp0.pow 2)).add (hp1.pow 2)).add (hp2.pow 2))).div_const 2
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  intro k
  have heq : (fun u : Euc 3 => (stereoPullback Q u).ofLp k) =
      fun u => ((1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) / 2) *
        ((Q.eval (invStereo u)).ofLp k.succ + u.ofLp k * (Q.eval (invStereo u)).ofLp 0) :=
    funext fun u => fderiv_stereo_invStereo u (Q.eval (invStereo u)) k
  change ContDiff ℝ ∞ (fun u : Euc 3 => (stereoPullback Q u).ofLp k)
  rw [heq]
  have hqk : ContDiff ℝ ∞ (fun u => (Q.eval (invStereo u)).ofLp k.succ) :=
    (EuclideanSpace.proj k.succ : Euc 4 →L[ℝ] ℝ).contDiff.comp hQ_cd
  have hq0 : ContDiff ℝ ∞ (fun u => (Q.eval (invStereo u)).ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).contDiff.comp hQ_cd
  have huk : ContDiff ℝ ∞ (fun u : Euc 3 => u.ofLp k) := (EuclideanSpace.proj k : Euc 3 →L[ℝ] ℝ).contDiff
  exact hS.mul (hqk.add (huk.mul hq0))

/-- Exact polynomial realization identity:
`(stereoPolyField Q).eval u = stereoMult Q u • stereoPullback Q u` for all `u ∈ ℝ³`! -/
theorem stereoPolyField_eq_mul_pullback (Q : PolyVectorField 4) (u : Euc 3) :
    (stereoPolyField Q).eval u = stereoMult Q u • stereoPullback Q u := by
  set S : ℝ := 1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2
  have hSne : S ≠ 0 := by positivity
  ext k
  change ((stereoPolyField Q).eval u).ofLp k = stereoMult Q u * (fderiv ℝ stereo (invStereo u) (Q.eval (invStereo u))).ofLp k
  rw [fderiv_stereo_invStereo u (Q.eval (invStereo u)) k]
  have hev : ((stereoPolyField Q).eval u).ofLp k =
      S ^ maxDeg4 Q * ((Q.eval (invStereo u)).ofLp k.succ + u.ofLp k * (Q.eval (invStereo u)).ofLp 0) := by
    simp only [PolyVectorField.eval, stereoPolyField, WithLp.ofLp_toLp, map_add, map_mul, MvPolynomial.eval_X]
    rw [eval_clearStereoPoly (comps_totalDegree_le_maxDeg4 Q k.succ) u,
        eval_clearStereoPoly (comps_totalDegree_le_maxDeg4 Q 0) u]
    change S ^ maxDeg4 Q * (Q.eval (invStereo u)).ofLp k.succ +
      u.ofLp k * (S ^ maxDeg4 Q * (Q.eval (invStereo u)).ofLp 0) =
      S ^ maxDeg4 Q * ((Q.eval (invStereo u)).ofLp k.succ + u.ofLp k * (Q.eval (invStereo u)).ofLp 0)
    ring
  rw [hev]
  unfold stereoMult
  dsimp only [S] at *
  field_simp [hSne]

/-! ### 2. Stereographic pullback of embedded tori, invariance, and normal hyperbolicity -/

/-- Pull back a `C^∞` embedded `2`-torus on `S³ \ {(1,0,0,0)}` to a `C^∞` embedded `2`-torus in `ℝ³`. -/
noncomputable def stereoTorus (T : EmbeddedTorus ∞ 2 4 (unitSphere 4))
    (hdom : ∀ θ : Euc 2, T.param θ ∈ stereoDomain) :
    EmbeddedTorus ∞ 2 3 Set.univ where
  param := fun θ => stereo (T.param θ)
  smooth := contDiffOn_univ.mp (contDiffOn_stereo.comp T.smooth.contDiffOn fun θ _ => hdom θ)
  periodic := fun θ k => by dsimp only; rw [T.periodic θ k]
  injModZ := fun θ₁ θ₂ heq => by
    have hinv := congrArg invStereo heq
    rw [invStereo_stereo (T.subset_ambient θ₁) (hdom θ₁),
        invStereo_stereo (T.subset_ambient θ₂) (hdom θ₂)] at hinv
    exact T.injModZ θ₁ θ₂ hinv
  immersion := fun θ v₁ v₂ hfv => by
    have hcomp : invStereo ∘ (fun η => stereo (T.param η)) = T.param :=
      funext fun η => invStereo_stereo (T.subset_ambient η) (hdom η)
    have hst_diff : DifferentiableAt ℝ (fun η => stereo (T.param η)) θ :=
      (contDiffOn_univ.mp (contDiffOn_stereo.comp T.smooth.contDiffOn fun η _ => hdom η)).differentiable (by simp) θ
    have hchain := fderiv_comp θ (contDiff_invStereo.differentiable (by simp) _) hst_diff
    rw [hcomp] at hchain
    apply T.immersion θ
    rw [hchain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hfv]
  subset_ambient := fun _ => Set.mem_univ _

lemma stereoTorus_carrier (T : EmbeddedTorus ∞ 2 4 (unitSphere 4))
    (hdom : ∀ θ, T.param θ ∈ stereoDomain) :
    (stereoTorus T hdom).carrier = stereo '' T.carrier := by
  ext u; simp [EmbeddedTorus.carrier, stereoTorus]

lemma stereoTorus_disjoint (T₁ T₂ : EmbeddedTorus ∞ 2 4 (unitSphere 4))
    (h1 : ∀ θ, T₁.param θ ∈ stereoDomain) (h2 : ∀ θ, T₂.param θ ∈ stereoDomain)
    (hdisj : Disjoint T₁.carrier T₂.carrier) :
    Disjoint (stereoTorus T₁ h1).carrier (stereoTorus T₂ h2).carrier := by
  rw [Set.disjoint_left]
  rintro u ⟨θ₁, rfl⟩ ⟨θ₂, heq⟩
  have hinv := congrArg invStereo heq
  change invStereo (stereo (T₂.param θ₂)) = invStereo (stereo (T₁.param θ₁)) at hinv
  rw [invStereo_stereo (T₂.subset_ambient θ₂) (h2 θ₂),
      invStereo_stereo (T₁.subset_ambient θ₁) (h1 θ₁)] at hinv
  exact Set.disjoint_left.mp hdisj ⟨θ₁, rfl⟩ ⟨θ₂, hinv⟩

/-- Any trajectory `γ` of `Q` on `S³ ∩ stereoDomain` maps under `stereo` to an exact trajectory
of `stereoPullback Q`! -/
lemma hasDerivAt_stereo_traj {Q : PolyVectorField 4} {γ : ℝ → Euc 4} {t : ℝ}
    (hsph : γ t ∈ unitSphere 4) (hdom : γ t ∈ stereoDomain)
    (hγ : HasDerivAt γ (Q.eval (γ t)) t) :
    HasDerivAt (fun s => stereo (γ s)) (stereoPullback Q (stereo (γ t))) t := by
  have hst_diff : DifferentiableAt ℝ stereo (γ t) :=
    (contDiffOn_stereo.differentiableOn (by simp) (γ t) hdom).differentiableAt (isOpen_stereoDomain.mem_nhds hdom)
  have h1 := hst_diff.hasFDerivAt.comp_hasDerivAt t hγ
  simpa [stereoPullback, invStereo_stereo hsph hdom, Function.comp_def] using h1

/-- `IsInvariantSet` transfers from `Q` on `S³` to `stereoPullback Q` and `stereoPolyField Q` on `ℝ³`. -/
theorem stereoPolyField_isInvariantSet {Q : PolyVectorField 4}
    {K : Set (Euc 4)} (hK : IsCompact K) (hKdom : K ⊆ stereoDomain)
    (hinv : IsInvariantSet Q.eval (unitSphere 4) K) :
    IsInvariantSet (stereoPolyField Q).eval Set.univ (stereo '' K) := by
  have hK_img_comp : IsCompact (stereo '' K) := hK.image_of_continuousOn (contDiffOn_stereo.continuousOn.mono hKdom)
  have hinv_pull : IsInvariantSet (stereoPullback Q) Set.univ (stereo '' K) := by
    refine ⟨subset_univ _, ?_⟩
    rintro _ ⟨p, hpK, rfl⟩
    obtain ⟨γ, hγ0, hγ⟩ := hinv.2 p hpK
    refine ⟨fun t => stereo (γ t), by dsimp only; rw [hγ0], fun t => ⟨⟨γ t, (hγ t).1, rfl⟩, ?_⟩⟩
    exact hasDerivAt_stereo_traj (hinv.1 (hγ t).1) (hKdom (hγ t).1) (hγ t).2
  have hrew : (stereoPolyField Q).eval = fun u => stereoMult Q u • stereoPullback Q u :=
    funext (stereoPolyField_eq_mul_pullback Q)
  rw [hrew]
  exact timeReparam_isInvariantSet (stereoMult_contDiff Q) hK_img_comp
    (fun u _ => stereoMult_pos Q u) hinv_pull

/-- `SmoothlyConjToDiophantineFlow` transfers from `Q` on `S³` to `stereoPullback Q` on `ℝ³`. -/
theorem stereoPullback_smoothlyConjToDiophantineFlow {Q : PolyVectorField 4}
    (T : EmbeddedTorus ∞ 2 4 (unitSphere 4)) (hdom : ∀ θ, T.param θ ∈ stereoDomain)
    (hconj : SmoothlyConjToDiophantineFlow Q.eval T) :
    SmoothlyConjToDiophantineFlow (stereoPullback Q) (stereoTorus T hdom) := by
  obtain ⟨freq, hdioph, e, he_carr, he_traj⟩ := hconj
  have he_dom : ∀ θ, e.param θ ∈ stereoDomain := fun θ => by
    have : e.param θ ∈ T.carrier := he_carr ▸ ⟨θ, rfl⟩
    rcases this with ⟨θ', hθ'⟩; rw [← hθ']; exact hdom θ'
  refine ⟨freq, hdioph, stereoTorus e he_dom, ?_, fun θ t => ?_⟩
  · rw [stereoTorus_carrier, stereoTorus_carrier, he_carr]
  · exact hasDerivAt_stereo_traj (e.subset_ambient _) (he_dom _) (he_traj θ t)

/-- `∀ j ≥ 1, IsAbsJNormallyAttracting` transfers from `Q` on `S³` to `stereoPolyField Q` on `ℝ³`! -/
theorem stereoPolyField_isAbsJNormallyAttracting_all {Q : PolyVectorField 4}
    (htang_Q : TangentToSphere Q.eval)
    (T : EmbeddedTorus ∞ 2 4 (unitSphere 4)) (hdom : ∀ θ, T.param θ ∈ stereoDomain)
    (hnhi : ∀ k : ℕ, 1 ≤ k → IsAbsJNormallyAttracting Q.eval T k) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (stereoPolyField Q).eval (stereoTorus T hdom) j := by
  -- First transfer to stereoPullback Q (exact diffeomorphism), then time-reparametrize by stereoMult Q!
  have hpull_nhi : ∀ k : ℕ, 1 ≤ k → IsAbsJNormallyAttracting (stereoPullback Q) (stereoTorus T hdom) k := by
    intro k hk
    obtain ⟨Φ, C, lam, nu, hC, hlam, hnu, hkl, htang, hnorm⟩ := hnhi k hk
    let T' := stereoTorus T hdom
    have hinv_T : IsInvariantSet Q.eval (unitSphere 4) T.carrier :=
      ⟨by rintro _ ⟨θ, rfl⟩; exact T.subset_ambient θ,
       fun p hp => ⟨fun t => Φ.flow t p, Φ.flow_zero p hp, fun t => ⟨Φ.mem_inv t p hp, Φ.is_traj p hp t⟩⟩⟩
    have hinv_T' : IsInvariantSet (stereoPullback Q) Set.univ T'.carrier := by
      refine ⟨subset_univ _, ?_⟩
      rintro _ ⟨θ, rfl⟩
      obtain ⟨γ, hγ0, hγ⟩ := hinv_T.2 (T.param θ) ⟨θ, rfl⟩
      refine ⟨fun t => stereo (γ t), by dsimp only; rw [hγ0]; rfl, fun t => ?_⟩
      rcases (hγ t).1 with ⟨θt, hθt⟩
      exact ⟨⟨θt, by change stereo (T.param θt) = stereo (γ t); rw [hθt]⟩,
        hasDerivAt_stereo_traj (T.subset_ambient θt |> fun h => hθt ▸ h) (hθt ▸ hdom θt) (hγ t).2⟩
    obtain ⟨Ψ, _, _⟩ := localFlowAlong_of_isInvariantSet (stereoPullback_contDiff Q) T'.isCompact_carrier hinv_T'
    -- Pushforward identity: fderiv invStereo u (stereoPullback Q u) = Q.eval (invStereo u)!
    have hpush : ∀ u : Euc 3, fderiv ℝ invStereo u (stereoPullback Q u) = Q.eval (invStereo u) := by
      intro u
      set x := invStereo u
      have hx_sph : x ∈ unitSphere 4 := invStereo_mem_sphere u
      have hx_dom : x ∈ stereoDomain := invStereo_mem_stereoDomain u
      set q := Q.eval x
      have hqt : inner ℝ q x = 0 := htang_Q x hx_sph
      -- Wait: invStereo ∘ stereo = id on S³ ∩ stereoDomain!
      -- Even simpler: curve γ(s) = (x + s • q) / ‖x + s • q‖ stays on S³, has γ(0) = x, γ'(0) = q!
      -- Since invStereo (stereo (γ s)) = γ s near s = 0, differentiating gives d(invStereo) (d(stereo) q) = q!
      let γ : ℝ → Euc 4 := fun s => ‖x + s • q‖⁻¹ • (x + s • q)
      have hx_norm : ‖x‖ = 1 := hx_sph
      have hline_d : HasDerivAt (fun s : ℝ => x + s • q) q 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add x
      have hsq_d : HasDerivAt (fun s : ℝ => ‖x + s • q‖ ^ 2) 0 0 := by
        have h1 : (fun s : ℝ => ‖x + s • q‖ ^ 2) = fun s => inner ℝ (x + s • q) (x + s • q) :=
          funext fun s => (real_inner_self_eq_norm_sq _).symm
        rw [h1]
        have hd := hline_d.inner ℝ hline_d
        convert hd using 1
        simp only [zero_smul, add_zero]
        have hqt' : inner ℝ x q = 0 := by rw [real_inner_comm]; exact hqt
        rw [hqt, hqt', add_zero]
      have hnorm_d : HasDerivAt (fun s : ℝ => ‖x + s • q‖) 0 0 := by
        have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt (‖x + s • q‖ ^ 2)) (1 / (2 * Real.sqrt (‖x + (0 : ℝ) • q‖ ^ 2)) * 0) 0 :=
          (Real.hasDerivAt_sqrt (by rw [zero_smul, add_zero, hx_norm]; norm_num : ‖x + (0 : ℝ) • q‖ ^ 2 ≠ 0)).comp 0 hsq_d
        have heq : (fun s : ℝ => Real.sqrt (‖x + s • q‖ ^ 2)) = fun s => ‖x + s • q‖ :=
          funext fun s => Real.sqrt_sq (norm_nonneg _)
        rw [heq, mul_zero] at hsqrt
        exact hsqrt
      have hinv_d : HasDerivAt (fun s : ℝ => ‖x + s • q‖⁻¹) 0 0 := by
        have h1 : HasDerivAt (fun s : ℝ => ‖x + s • q‖⁻¹) (-0 / ‖x + (0 : ℝ) • q‖ ^ 2) 0 :=
          hnorm_d.inv (by rw [zero_smul, add_zero, hx_norm]; norm_num)
        simpa using h1
      have hγ_d : HasDerivAt γ q 0 := by
        have h1 := hinv_d.smul hline_d
        convert h1 using 1
        simp [hx_norm]
      have hγ0 : γ 0 = x := by simp [γ, hx_norm]
      have hγ_sph : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ unitSphere 4 ∧ γ s ∈ stereoDomain := by
        have hcont : ContinuousAt γ 0 := hγ_d.continuousAt
        have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ stereoDomain := hcont.eventually (isOpen_stereoDomain.mem_nhds (hγ0 ▸ hx_dom))
        have h0_pos : (0 : ℝ) < ‖x + (0 : ℝ) • q‖ := by rw [zero_smul, add_zero, hx_norm]; norm_num
        have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (0 : ℝ) < ‖x + s • q‖ :=
          hline_d.continuousAt.norm.eventually (lt_mem_nhds h0_pos)
        filter_upwards [h1, h2] with s hs1 hs2
        refine ⟨?_, hs1⟩
        change ‖‖x + s • q‖⁻¹ • (x + s • q)‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2), inv_mul_cancel₀ (ne_of_gt hs2)]
      have hst_diff : DifferentiableAt ℝ stereo x :=
        (contDiffOn_stereo.differentiableOn (by simp) x hx_dom).differentiableAt (isOpen_stereoDomain.mem_nhds hx_dom)
      have hst_d : HasDerivAt (fun s => stereo (γ s)) (stereoPullback Q u) 0 := by
        have h1 := (show HasFDerivAt stereo (fderiv ℝ stereo x) (γ 0) by rw [hγ0]; exact hst_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_d
        exact h1
      have hcomp_d : HasDerivAt (fun s => invStereo (stereo (γ s)))
          (fderiv ℝ invStereo u (stereoPullback Q u)) 0 := by
        have h0 : stereo (γ 0) = u := by rw [hγ0]; exact stereo_invStereo u
        have h1 := (show HasFDerivAt invStereo (fderiv ℝ invStereo u) (stereo (γ 0)) by
          rw [h0]; exact (contDiff_invStereo.differentiable (by simp) u).hasFDerivAt).comp_hasDerivAt 0 hst_d
        exact h1
      have hev_eq : (fun s => invStereo (stereo (γ s))) =ᶠ[𝓝 (0 : ℝ)] γ := by
        filter_upwards [hγ_sph] with s ⟨hs1, hs2⟩
        exact invStereo_stereo hs1 hs2
      exact (hcomp_d.congr_of_eventuallyEq hev_eq.symm).unique hγ_d
    -- Conjugacy of flows on an open neighborhood of T'.carrier: invStereo (Ψ.flow t u) = Φ.flow t (invStereo u)!
    have hconj_flow : ∀ (t : ℝ) (θ : Euc 2),
        ∃ U : Set (Euc 3), IsOpen U ∧ T'.param θ ∈ U ∧
          ∀ u ∈ U, invStereo (Ψ.flow t u) = Φ.flow t (invStereo u) := by
      intro t θ
      let T_hor : ℝ := |t| + 1
      obtain ⟨U_Ψ, hUΨ_open, hKUΨ, hΨ0, hΨ_ode, _⟩ := Ψ.local_ode T_hor (by positivity)
      obtain ⟨U_Φ, hUΦ_open, hKUΦ, hΦ0, hΦ_ode, _⟩ := Φ.local_ode T_hor (by positivity)
      let U := U_Ψ ∩ invStereo ⁻¹' U_Φ
      have hU_open : IsOpen U := hUΨ_open.inter (hUΦ_open.preimage contDiff_invStereo.continuous)
      have hθ_U : T'.param θ ∈ U := by
        refine ⟨hKUΨ ⟨θ, rfl⟩, ?_⟩
        change invStereo (stereo (T.param θ)) ∈ U_Φ
        rw [invStereo_stereo (T.subset_ambient θ) (hdom θ)]
        exact hKUΦ ⟨θ, rfl⟩
      refine ⟨U, hU_open, hθ_U, fun u hu => ?_⟩
      exact ode_unique_Icc isOpen_univ ((ODEFlows.PolyVectorField.contDiff Q).of_le (by simp)).contDiffOn
        (by positivity : 0 ≤ T_hor) (fun _ _ => trivial) (fun _ _ => trivial)
        (fun s hs => by
          have h1 := (contDiff_invStereo.differentiable (by simp) (Ψ.flow s u)).hasFDerivAt.comp_hasDerivAt s (hΨ_ode u hu.1 s hs)
          simpa [hpush, Function.comp_def] using h1)
        (fun s hs => hΦ_ode (invStereo u) hu.2 s hs)
        (by rw [hΨ0 u hu.1, hΦ0 (invStereo u) hu.2])
        t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    -- Uniform operator norm bounds for fderiv invStereo on T'.carrier and fderiv stereo on T.carrier!
    have hK' : IsCompact T'.carrier := T'.isCompact_carrier
    have hK : IsCompact T.carrier := T.isCompact_carrier
    obtain ⟨M₁_val, hM₁_val⟩ := hK'.exists_bound_of_continuousOn
      ((contDiff_invStereo.of_le (by simp)).continuous_fderiv one_ne_zero).continuousOn
    let M₁ : ℝ := max M₁_val 0 + 1
    have hM₁_pos : 0 < M₁ := by positivity
    have hM₁_bd : ∀ u ∈ T'.carrier, ‖fderiv ℝ invStereo u‖ ≤ M₁ := fun u hu => by
      linarith [hM₁_val u hu, le_max_left M₁_val 0]
    have hK_dom : T.carrier ⊆ stereoDomain := by rintro _ ⟨θ, rfl⟩; exact hdom θ
    obtain ⟨M₂_val, hM₂_val⟩ := hK.exists_bound_of_continuousOn
      ((contDiffOn_stereo.continuousOn_fderiv_of_isOpen isOpen_stereoDomain (by simp)).mono hK_dom)
    let M₂ : ℝ := max M₂_val 0 + 1
    have hM₂_pos : 0 < M₂ := by positivity
    have hM₂_bd : ∀ x ∈ T.carrier, ‖fderiv ℝ stereo x‖ ≤ M₂ := fun x hx => by
      linarith [hM₂_val x hx, le_max_left M₂_val 0]
    -- Differential identities:
    --   fderiv (Ψ.flow t) (T'.param θ) v = fderiv stereo (Φ.flow t (T.param θ)) (fderiv (Φ.flow t) (T.param θ) (fderiv invStereo (T'.param θ) v))!
    have hDΨ_eq : ∀ (t : ℝ) (θ : Euc 2) (v : Euc 3),
        Ψ.flow t (T'.param θ) = stereo (Φ.flow t (T.param θ)) ∧
        fderiv ℝ (Ψ.flow t) (T'.param θ) v =
          fderiv ℝ stereo (Φ.flow t (T.param θ))
            (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v)) := by
      intro t θ v
      obtain ⟨U, hU_open, hθU, heqU⟩ := hconj_flow t θ
      have hinv_t : invStereo (T'.param θ) = T.param θ := invStereo_stereo (T.subset_ambient θ) (hdom θ)
      have hpt : Ψ.flow t (T'.param θ) = stereo (Φ.flow t (T.param θ)) := by
        have h1 := congrArg stereo (heqU (T'.param θ) hθU)
        rwa [stereo_invStereo, hinv_t] at h1
      refine ⟨hpt, ?_⟩
      -- On U, Ψ.flow t u = stereo (Φ.flow t (invStereo u))!
      have hev : Ψ.flow t =ᶠ[𝓝 (T'.param θ)] (fun u => stereo (Φ.flow t (invStereo u))) := by
        filter_upwards [hU_open.mem_nhds hθU] with u hu
        have h1 := congrArg stereo (heqU u hu)
        rwa [stereo_invStereo] at h1
      obtain ⟨U_Φ, hUΦ_open, hKUΦ, _, _, hΦ_diff⟩ := Φ.local_ode (|t| + 1) (by positivity)
      have hΦ_at : DifferentiableAt ℝ (Φ.flow t) (T.param θ) :=
        (hΦ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ (hKUΦ ⟨θ, rfl⟩)).differentiableAt
          (hUΦ_open.mem_nhds (hKUΦ ⟨θ, rfl⟩))
      have hΦ_dom : Φ.flow t (T.param θ) ∈ stereoDomain := by
        rcases Φ.mem_inv t (T.param θ) ⟨θ, rfl⟩ with ⟨θt, hθt⟩; rw [← hθt]; exact hdom θt
      have hst_at : DifferentiableAt ℝ stereo (Φ.flow t (T.param θ)) :=
        (contDiffOn_stereo.differentiableOn (by simp) _ hΦ_dom).differentiableAt (isOpen_stereoDomain.mem_nhds hΦ_dom)
      have hinv_at : DifferentiableAt ℝ invStereo (T'.param θ) := contDiff_invStereo.differentiable (by simp) _
      rw [hev.fderiv_eq]
      have hΦ_at' : DifferentiableAt ℝ (Φ.flow t) (invStereo (T'.param θ)) := by
        rw [hinv_t]; exact hΦ_at
      have hst_at' : DifferentiableAt ℝ stereo ((Φ.flow t ∘ invStereo) (T'.param θ)) := by
        change DifferentiableAt ℝ stereo (Φ.flow t (invStereo (T'.param θ)))
        rw [hinv_t]; exact hst_at
      have h1 := fderiv_comp (T'.param θ) hst_at' (hΦ_at'.comp (T'.param θ) hinv_at)
      have h2 := fderiv_comp (T'.param θ) hΦ_at' hinv_at
      change fderiv ℝ (stereo ∘ (Φ.flow t ∘ invStereo)) (T'.param θ) v = _
      rw [h1, h2]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, hinv_t]
    -- Tangent mapping: fderiv invStereo (T'.param θ) maps T'.tangentAt θ into T.tangentAt θ,
    -- AND maps ALL of ℝ³ into ambientTangent (unitSphere 4) (T.param θ)!
    have hinv_maps_tang : ∀ (θ : Euc 2) (v : Euc 3),
        v ∈ T'.tangentAt θ → fderiv ℝ invStereo (T'.param θ) v ∈ T.tangentAt θ := by
      rintro θ v ⟨w, rfl⟩
      have hcomp : invStereo ∘ T'.param = T.param := funext fun η => invStereo_stereo (T.subset_ambient η) (hdom η)
      have h1 := fderiv_comp θ (contDiff_invStereo.differentiable (by simp) _) (T'.smooth.differentiable (by simp) θ)
      rw [hcomp] at h1
      change ((fderiv ℝ invStereo (T'.param θ)).comp (fderiv ℝ T'.param θ)) w ∈ T.tangentAt θ
      rw [← h1]; exact ⟨w, rfl⟩
    have hinv_maps_ambient : ∀ (θ : Euc 2) (v : Euc 3),
        fderiv ℝ invStereo (T'.param θ) v ∈ ambientTangent (unitSphere 4) (T.param θ) := by
      intro θ v
      -- Since ‖invStereo (u + s • v)‖² = 1 identically, differentiating at s = 0 gives ⟪d(invStereo) v, invStereo u⟫ = 0!
      have hneq_univ : unitSphere 4 ≠ Set.univ := by
        intro h
        have h0 : (0 : Euc 4) ∈ unitSphere 4 := h.symm ▸ Set.mem_univ 0
        change ‖(0 : Euc 4)‖ = 1 at h0
        simp at h0
      unfold ambientTangent
      rw [if_neg hneq_univ, Submodule.mem_orthogonal]
      intro z hz
      rw [Submodule.mem_span_singleton] at hz
      rcases hz with ⟨c, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real]
      have hline : HasDerivAt (fun s : ℝ => invStereo (T'.param θ + s • v))
          (fderiv ℝ invStereo (T'.param θ) v) 0 := by
        have hl : HasDerivAt (fun s : ℝ => T'.param θ + s • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (T'.param θ)
        simpa [Function.comp_def] using (contDiff_invStereo.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl
      have hconst : (fun s : ℝ => inner ℝ (invStereo (T'.param θ + s • v)) (invStereo (T'.param θ + s • v))) =
          fun _ => (1 : ℝ) := funext fun s => by
        rw [real_inner_self_eq_norm_sq, show ‖invStereo (T'.param θ + s • v)‖ = 1 from invStereo_mem_sphere _]; norm_num
      have hd1 := hline.inner ℝ hline
      have hd2 : HasDerivAt (fun s : ℝ => inner ℝ (invStereo (T'.param θ + s • v)) (invStereo (T'.param θ + s • v))) 0 0 := by
        rw [hconst]; exact hasDerivAt_const 0 1
      have heq := hd1.unique hd2
      have hinv_eq : invStereo (T'.param θ) = T.param θ := invStereo_stereo (T.subset_ambient θ) (hdom θ)
      simp only [zero_smul, add_zero, hinv_eq] at heq
      have hcomm : inner ℝ (T.param θ) (fderiv ℝ invStereo (T'.param θ) v) = 0 := by
        have hsym : inner ℝ (fderiv ℝ invStereo (T'.param θ) v) (T.param θ) =
            inner ℝ (T.param θ) (fderiv ℝ invStereo (T'.param θ) v) := real_inner_comm _ _
        linarith
      rw [hcomm, mul_zero]
    have hst_maps_tang : ∀ (θ : Euc 2) (q : Euc 4),
        q ∈ T.tangentAt θ → fderiv ℝ stereo (T.param θ) q ∈ T'.tangentAt θ := by
      rintro θ q ⟨w, rfl⟩
      have hst_at : DifferentiableAt ℝ stereo (T.param θ) :=
        (contDiffOn_stereo.differentiableOn (by simp) _ (hdom θ)).differentiableAt (isOpen_stereoDomain.mem_nhds (hdom θ))
      have h1 := fderiv_comp θ hst_at (T.smooth.differentiable (by simp) θ)
      change ((fderiv ℝ stereo (T.param θ)).comp (fderiv ℝ T.param θ)) w ∈ T'.tangentAt θ
      rw [← h1]; exact ⟨w, rfl⟩
    -- Assemble IsAbsJNormallyAttracting for stereoPullback Q with C' = M₂ * C * M₁!
    refine ⟨Ψ, M₂ * C * M₁, lam, nu, by positivity, hlam, hnu, hkl, ?_, ?_⟩
    · intro t θ v hv
      rw [(hDΨ_eq t θ v).2]
      have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ stereo (Φ.flow t (T.param θ)))
        (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v))
      have h2 := htang t θ (fderiv ℝ invStereo (T'.param θ) v) (hinv_maps_tang θ v hv)
      have h3 := ContinuousLinearMap.le_opNorm (fderiv ℝ invStereo (T'.param θ)) v
      calc ‖fderiv ℝ stereo (Φ.flow t (T.param θ)) (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v))‖
          ≤ ‖fderiv ℝ stereo (Φ.flow t (T.param θ))‖ *
            ‖fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v)‖ := h1
        _ ≤ M₂ * (C * Real.exp (lam * |t|) * ‖fderiv ℝ invStereo (T'.param θ) v‖) :=
            mul_le_mul (hM₂_bd _ (Φ.mem_inv t _ ⟨θ, rfl⟩)) h2 (norm_nonneg _) hM₂_pos.le
        _ ≤ M₂ * (C * Real.exp (lam * |t|) * (M₁ * ‖v‖)) := by
            gcongr
            exact h3.trans (mul_le_mul_of_nonneg_right (hM₁_bd _ ⟨θ, rfl⟩) (norm_nonneg v))
        _ = (M₂ * C * M₁) * Real.exp (lam * |t|) * ‖v‖ := by ring
    · intro t ht θ v _
      rw [(hDΨ_eq t θ v).1, (hDΨ_eq t θ v).2]
      rcases Φ.mem_inv t (T.param θ) ⟨θ, rfl⟩ with ⟨θt, hθt⟩
      have hts_eq : T'.tangentSpace (stereo (Φ.flow t (T.param θ))) = T'.tangentAt θt := by
        rw [← hθt]; exact T'.tangentSpace_param θt
      have hts_T : T.tangentSpace (Φ.flow t (T.param θ)) = T.tangentAt θt := by
        rw [← hθt]; exact T.tangentSpace_param θt
      rw [hts_eq]
      have hq1 : quotNorm (T'.tangentAt θt)
          (fderiv ℝ stereo (Φ.flow t (T.param θ)) (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v))) ≤
          M₂ * quotNorm (T.tangentSpace (Φ.flow t (T.param θ)))
            (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v)) := by
        rw [hts_T, ← hθt]
        exact (quotNorm_map_le (fderiv ℝ stereo (T.param θt)) (hst_maps_tang θt) _).trans
          (mul_le_mul_of_nonneg_right (hM₂_bd _ ⟨θt, rfl⟩) (quotNorm_nonneg _ _))
      have hq2 := hnorm t ht θ (fderiv ℝ invStereo (T'.param θ) v) (hinv_maps_ambient θ v)
      have hq3 : quotNorm (T.tangentAt θ) (fderiv ℝ invStereo (T'.param θ) v) ≤
          M₁ * quotNorm (T'.tangentAt θ) v :=
        (quotNorm_map_le (fderiv ℝ invStereo (T'.param θ)) (hinv_maps_tang θ) v).trans
          (mul_le_mul_of_nonneg_right (hM₁_bd _ ⟨θ, rfl⟩) (quotNorm_nonneg _ _))
      calc quotNorm (T'.tangentAt θt) _
          ≤ M₂ * quotNorm (T.tangentSpace (Φ.flow t (T.param θ)))
              (fderiv ℝ (Φ.flow t) (T.param θ) (fderiv ℝ invStereo (T'.param θ) v)) := hq1
        _ ≤ M₂ * (C * Real.exp (-nu * t) * quotNorm (T.tangentAt θ) (fderiv ℝ invStereo (T'.param θ) v)) :=
            mul_le_mul_of_nonneg_left hq2 hM₂_pos.le
        _ ≤ M₂ * (C * Real.exp (-nu * t) * (M₁ * quotNorm (T'.tangentAt θ) v)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq3 (by positivity)) hM₂_pos.le
        _ = (M₂ * C * M₁) * Real.exp (-nu * t) * quotNorm (T'.tangentAt θ) v := by ring
  -- Now time-reparametrize stereoPullback Q by stereoMult Q > 0!
  have hrew : (stereoPolyField Q).eval = fun u => stereoMult Q u • stereoPullback Q u :=
    funext (stereoPolyField_eq_mul_pullback Q)
  rw [hrew]
  exact timeReparam_isAbsJNormallyAttracting_all (stereoPullback_contDiff Q) (stereoMult_contDiff Q)
    (stereoTorus T hdom) (fun u _ => stereoMult_pos Q u) hpull_nhi

end AttractingTori.Proofs.StereoTransfer