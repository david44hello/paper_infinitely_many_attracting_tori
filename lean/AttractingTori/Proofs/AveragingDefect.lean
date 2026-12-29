-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingMain
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.AveragingDefect

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex
open AttractingTori.Proofs.AveragingCore AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.Order6Averaging AttractingTori.Proofs.AveragingMain

/-!
# Order-6 Averaging Defect Bound (`O(η^7)`) & Pulled-Back Vector Field

Starting from the stage-6 averaging data `D6 := avgStage N hs₀ hR₀ hR₀_le h v₂ 6` of
`AveragingMain`, this module proves:
1. `avgStage_A_eval_eq_coeff00`: `Aφ q` and `As q` are independent of `(θ, φ)`.
2. `avgStage_homological_phi` & `avgStage_homological_s`: exact homological equations for
   `q ∈ Finset.Icc 1 6` expressed directly in terms of `D6`.
3. `norm_defectPhi_le` & `norm_defectS_le`: exact cancellation of `z^0 .. z^6` and uniform
   `O(η^7)` holomorphic bounds on `{|Im φ| ≤ δ_φ} × ball s₀ (radQ R₀ 8) × ball c₀ (radQ R₀ 8)`
   for all `θ ∈ ℝ`.
4. `pulledBack_remainder`: 2×2 Cramer inversion of `D_y W = I + O(η)` producing the
   pulled-back remainder `(Rφ, Rs)` of size `O(η^7)`, separately holomorphic in `(φ, s, c)`,
   real-valued on reals, `2π`-periodic in `(θ, φ)`, satisfying the exact ODE conjugacy identity
   `W_θ + (D_y W)(A + R) = V_orig(θ, W)`.
-/

/-- Clamped `iterDS` for orders `≤ 5` (`min b 5`), avoiding proof obligations inside sums! -/
noncomputable abbrev iterDS5 {s₀ c₀ R₀ : ℝ} (hR₀ : 0 < R₀) {J : ℕ} (b : ℕ) (F : WPoly s₀ c₀ R₀ J) :
    WPoly s₀ c₀ (R₀ - ((min b 5 : ℕ) : ℝ) * (R₀ / 12)) J :=
  iterDS (R₀ / 12) (by positivity) (min b 5) (by
    have hle : ((min b 5 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.min_le_right b 5
    nlinarith) F

section Defect

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-- Shorthand for the stage-6 averaging solution on `radQ R₀ 6 = R₀ / 2`. -/
noncomputable abbrev D6 : AvgData s₀ c₀ (radQ R₀ 6) :=
  avgStage N hs₀ hR₀ hR₀_le h v₂ 6 (by omega)

/-- Shorthand for `dS` of a `WPoly` on `radQ R₀ 6` shrunk to `radQ R₀ 7`. -/
noncomputable abbrev dS67 {J : ℕ} (F : WPoly s₀ c₀ (radQ R₀ 6) J) :
    WPoly s₀ c₀ (radQ R₀ 7) J :=
  F.dS (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (by omega))

/-- Coordinate shift `Δφ = ∑_{q=1}^6 U_q^φ`. -/
noncomputable def deltaPhi (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).eval θ φ s c

/-- Coordinate shift `Δs = ∑_{q=1}^6 U_q^s`. -/
noncomputable def deltaS (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).eval θ φ s c

/-- Averaged angular drift `Bφ = ∑_{q=1}^6 A_q^φ` (independent of `θ, φ`). -/
noncomputable def Bphi (s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q).coeff 0 0 s c

/-- Averaged radial drift `Bs = ∑_{q=1}^6 A_q^s` (independent of `θ, φ`). -/
noncomputable def Bs (s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).As q).coeff 0 0 s c

/-- Partial derivatives of `Δφ` and `Δs`. -/
noncomputable def dθDeltaPhi (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).evalDTheta θ φ s c

noncomputable def dφDeltaPhi (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).dPhi.eval θ φ s c

noncomputable def dsDeltaPhi (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, (dS67 hR₀ ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q)).eval θ φ s c

noncomputable def dθDeltaS (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).evalDTheta θ φ s c

noncomputable def dφDeltaS (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).dPhi.eval θ φ s c

noncomputable def dsDeltaS (θ φ s c : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc 1 6, (dS67 hR₀ ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q)).eval θ φ s c

/-- The two defect components at `z = 1`. -/
noncomputable def defPhi (θ φ s c : ℂ) : ℂ :=
  (2 * (N : ℂ) + s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) -
    dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c -
    (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * (2 * (N : ℂ) + s + Bphi N hs₀ hR₀ hR₀_le h v₂ s c) -
    dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c * Bs N hs₀ hR₀ hR₀_le h v₂ s c

noncomputable def defS (θ φ s c : ℂ) : ℂ :=
  h.eval θ (φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c +
    v₂.eval θ (φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c -
    dθDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c -
    dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c * (2 * (N : ℂ) + s + Bphi N hs₀ hR₀ hR₀_le h v₂ s c) -
    (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * Bs N hs₀ hR₀ hR₀_le h v₂ s c

/-! ### 1. Angle-independence of `Aφ, As` and exact homological equations on `D6` -/

/-- Every `Aφ k, As k` at stage `m ≤ 6` is supported only on mode `(0, 0)`, so its `eval` equals
its `(0, 0)` coefficient identically! -/
lemma avgStage_A_supp (m : ℕ) (hm : m ≤ 6) (k : ℕ) :
    ∀ n j s c, (n ≠ 0 ∨ j ≠ 0) →
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Aφ k).coeff n j s c = 0 ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).As k).coeff n j s c = 0 := by
  induction m with
  | zero => intro n j s c _; exact ⟨rfl, rfl⟩
  | succ q ih =>
    intro n j s c hnj
    have ihq := ih (by omega) n j s c hnj
    dsimp only [avgStage, avgStep]
    by_cases hlt : k < q + 1
    · simp only [hlt, ↓reduceIte]; exact ihq
    · by_cases heq : k = q + 1
      · simp only [hlt, heq, ↓reduceIte, WPoly.mean]
        have hnot : ¬(n = 0 ∧ j = 0) := by tauto
        simp [hnot]
      · simp [hlt, heq, WPoly.zero]

lemma avgStage_A_eval_eq_coeff00 (m : ℕ) (hm : m ≤ 6) (k : ℕ) (θ φ s c : ℂ) :
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Aφ k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).Aφ k).coeff 0 0 s c ∧
    ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).As k).eval θ φ s c =
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ m hm).As k).coeff 0 0 s c := by
  have hsupp := avgStage_A_supp N hs₀ hR₀ hR₀_le h v₂ m hm k
  constructor <;> {
    unfold WPoly.eval
    rw [tsum_eq_single (0 : ℤ)]
    · simp
    · intro n hn
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
      first | rw [(hsupp n 0 s c (Or.inl hn)).1, zero_mul] | rw [(hsupp n 0 s c (Or.inl hn)).2, zero_mul]
  }

/-- Helper: two `WPoly`s of the same degree `J` with identical `coeff` have identical `eval`,
`evalDTheta`, `dPhi.eval`, and `dS.eval`. -/
lemma wpoly_eval_congr_coeff {rad₁ rad₂ : ℝ} {J : ℕ}
    {F : WPoly s₀ c₀ rad₁ J} {G : WPoly s₀ c₀ rad₂ J}
    (hc : F.coeff = G.coeff) (θ φ s c : ℂ) :
    F.eval θ φ s c = G.eval θ φ s c ∧
    F.evalDTheta θ φ s c = G.evalDTheta θ φ s c ∧
    F.dPhi.eval θ φ s c = G.dPhi.eval θ φ s c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [WPoly.eval, WPoly.evalDTheta, WPoly.dPhi, hc]

lemma wpoly_dS_eval_congr_coeff {rad₁ rad₁' rad₂ rad₂' : ℝ} {J : ℕ}
    {F : WPoly s₀ c₀ rad₁ J} {G : WPoly s₀ c₀ rad₂ J}
    (hR₁ : 0 < rad₁) (hrR₁ : rad₁' < rad₁) (hR₂ : 0 < rad₂) (hrR₂ : rad₂' < rad₂)
    (hc : F.coeff = G.coeff) (θ φ s c : ℂ) :
    (F.dS hR₁ hrR₁).eval θ φ s c = (G.dS hR₂ hrR₂).eval θ φ s c := by
  simp [WPoly.eval, WPoly.dS, hc]

/-- Helper: `zPow` and `zMul` evaluation depends only on `k ≤ M` coefficients! -/
lemma eval_zPow_congr_coeff {rad₁ rad₂ : ℝ} (P₁ : ZSeries s₀ c₀ rad₁) (P₂ : ZSeries s₀ c₀ rad₂)
    {M : ℕ} (hP : ∀ k ≤ M, (P₁ k).coeff = (P₂ k).coeff)
    (a : ℕ) (θ : ℝ) {φ s c : ℂ}
    (hs₁ : s ∈ ball (s₀ : ℂ) rad₁) (hc₁ : c ∈ ball (c₀ : ℂ) rad₁)
    (hs₂ : s ∈ ball (s₀ : ℂ) rad₂) (hc₂ : c ∈ ball (c₀ : ℂ) rad₂) :
    ∀ q ≤ M, (zPow P₁ a q).eval (θ : ℂ) φ s c = (zPow P₂ a q).eval (θ : ℂ) φ s c := by
  induction a with
  | zero =>
    intro q _
    cases q with
    | zero => simp [zPow, zOne, eval_wpolyOne]
    | succ q => simp [zPow, zOne, WPoly.eval_zero]
  | succ a ih =>
    intro q hq
    rw [zPow, zPow]; unfold zMul
    rw [eval_wpolySumRange (q + 1) _ θ hs₁ hc₁, eval_wpolySumRange (q + 1) _ θ hs₂ hc₂]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte, eval_wpolyCast,
      WPoly.eval_mul _ _ θ hs₁ hc₁, WPoly.eval_mul _ _ θ hs₂ hc₂]
    rw [ih k (hk'.trans hq), (wpoly_eval_congr_coeff (hP (q - k) (by omega)) _ _ _ _).1]

lemma eval_zMul_congr_coeff {rad₁ rad₂ : ℝ}
    (P₁ Q₁ : ZSeries s₀ c₀ rad₁) (P₂ Q₂ : ZSeries s₀ c₀ rad₂)
    {M : ℕ} (θ : ℝ) {φ s c : ℂ}
    (hP : ∀ k ≤ M, (P₁ k).eval (θ : ℂ) φ s c = (P₂ k).eval (θ : ℂ) φ s c)
    (hQ : ∀ k ≤ M, (Q₁ k).eval (θ : ℂ) φ s c = (Q₂ k).eval (θ : ℂ) φ s c)
    (hs₁ : s ∈ ball (s₀ : ℂ) rad₁) (hc₁ : c ∈ ball (c₀ : ℂ) rad₁)
    (hs₂ : s ∈ ball (s₀ : ℂ) rad₂) (hc₂ : c ∈ ball (c₀ : ℂ) rad₂) :
    ∀ q ≤ M, (zMul P₁ Q₁ q).eval (θ : ℂ) φ s c = (zMul P₂ Q₂ q).eval (θ : ℂ) φ s c := by
  intro q hq
  unfold zMul
  rw [eval_wpolySumRange (q + 1) _ θ hs₁ hc₁, eval_wpolySumRange (q + 1) _ θ hs₂ hc₂]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [hk', ↓reduceDIte, eval_wpolyCast,
    WPoly.eval_mul _ _ θ hs₁ hc₁, WPoly.eval_mul _ _ θ hs₂ hc₂]
  rw [hP k (hk'.trans hq), hQ (q - k) (by omega)]

/-- Exact homological equation for `Uφ q` (`1 ≤ q ≤ 6`) expressed directly in terms of `D6`! -/
lemma avgStage_homological_phi {q : ℕ} (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (θ : ℝ) (φ : ℂ) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) (radQ R₀ 7)) (hc : c ∈ ball (c₀ : ℂ) (radQ R₀ 7)) :
    let D := D6 N hs₀ hR₀ hR₀_le h v₂
    (D.Uφ q).evalDTheta (θ : ℂ) φ s c + (2 * (N : ℂ) + s) * (D.Uφ q).dPhi.eval (θ : ℂ) φ s c +
      (D.Aφ q).coeff 0 0 s c =
    (D.Us q).eval (θ : ℂ) φ s c -
      ∑ p ∈ Finset.Ico 1 q,
        ((D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
         (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c) := by
  intro D
  have hs6 : s ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hc6 : c ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  have hsq : s ∈ ball (s₀ : ℂ) (radQ R₀ q) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hcq : c ∈ ball (c₀ : ℂ) (radQ R₀ q) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  -- Express D.Uφ q, D.Us q, D.Aφ q at stage q via avgStage_coeff_mono!
  have hmono_q := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ hq6 (by omega) q (le_refl q)
  let prev := avgStage N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega)
  let Bq_s := computeBs hR₀ h v₂ q hq1 hq6 prev
  let Uq_s := Bq_s.solveL N hs₀ ((radQ_le_R₀ hR₀ q).trans hR₀_le) hq6
  let Bq_phi := computeBphi hR₀ q hq1 hq6 prev Uq_s
  let Uq_phi := Bq_phi.solveL N hs₀ ((radQ_le_R₀ hR₀ q).trans hR₀_le) hq6
  -- Show stage q's Uφ q = Uq_phi, Us q = Uq_s, Aφ q = Bq_phi.mean!
  have hDq_eq : ((avgStage N hs₀ hR₀ hR₀_le h v₂ q hq6).Uφ q).coeff = Uq_phi.coeff ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ q hq6).Us q).coeff = Uq_s.coeff ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ q hq6).Aφ q).coeff = Bq_phi.mean.coeff := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    dsimp only [avgStage, avgStep, Uq_phi, Uq_s, Bq_phi, Bq_s, prev]
    simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte]
    exact ⟨rfl, rfl, rfl⟩
  have hUφ_c : (D.Uφ q).coeff = Uq_phi.coeff := hmono_q.1.trans hDq_eq.1
  have hUs_c : (D.Us q).coeff = Uq_s.coeff := hmono_q.2.1.trans hDq_eq.2.1
  have hAφ_c : (D.Aφ q).coeff = Bq_phi.mean.coeff := hmono_q.2.2.1.trans hDq_eq.2.2
  -- Apply WPoly.eval_solveL_homological to Bq_phi!
  have hhom := WPoly.eval_solveL_homological N hs₀ ((radQ_le_R₀ hR₀ q).trans hR₀_le) hq6 Bq_phi θ φ hsq hcq
  have hhom' : Uq_phi.evalDTheta (θ : ℂ) φ s c + (2 * (N : ℂ) + s) * Uq_phi.dPhi.eval (θ : ℂ) φ s c +
      Bq_phi.mean.eval (θ : ℂ) φ s c = Bq_phi.eval (θ : ℂ) φ s c := by
    dsimp only [Uq_phi]
    linear_combination hhom
  rw [(wpoly_eval_congr_coeff hUφ_c _ _ _ _).2.1, (wpoly_eval_congr_coeff hUφ_c _ _ _ _).2.2]
  have hAφ_eval : (D.Aφ q).coeff 0 0 s c = Bq_phi.mean.eval (θ : ℂ) φ s c := by
    rw [WPoly.eval_mean, hAφ_c]; simp [WPoly.mean]
  rw [hAφ_eval, hhom']
  -- Evaluate Bq_phi.eval = Uq_s.eval - ∑_{p ∈ Ico 1 q} (...)!
  unfold Bq_phi computeBphi
  rw [WPoly.eval_add _ _ θ hsq hcq, (wpoly_eval_congr_coeff hUs_c _ _ _ _).1]
  rw [eval_wpolySumRange q _ θ hsq hcq]
  -- Split off p = 0 (which gives 0 since prev.Uφ 0 = 0!) and convert range q to Ico 1 q!
  have hle_q : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  have hR_prev : 0 < radQ R₀ (q - 1) := radQ_pos hR₀ (by omega)
  have hlt_prev : radQ R₀ q < radQ R₀ (q - 1) := radQ_strictAnti hR₀ (by omega)
  have hsplit0 : ∑ p ∈ Finset.range q,
      (if hp : p < q then
        ((((zShrink hle_q prev.Uφ p).dPhi.mul ((prev.Aφ (q - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q)).add
          ((((prev.Uφ p).dS hR_prev hlt_prev).mul ((prev.As (q - p)).shrink hle_q)).widenJ (by omega : p + 0 ≤ q))).neg
      else WPoly.zero s₀ c₀ (radQ R₀ q) q).eval (θ : ℂ) φ s c =
      - ∑ p ∈ Finset.Ico 1 q,
        ((D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
         (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c) := by
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hp0 : (if hp : (0 : ℕ) < q then
        ((((zShrink hle_q prev.Uφ 0).dPhi.mul ((prev.Aφ (q - 0)).shrink hle_q)).widenJ (by omega : 0 + 0 ≤ q)).add
          ((((prev.Uφ 0).dS hR_prev hlt_prev).mul ((prev.As (q - 0)).shrink hle_q)).widenJ (by omega : 0 + 0 ≤ q))).neg
      else WPoly.zero s₀ c₀ (radQ R₀ q) q).eval (θ : ℂ) φ s c = 0 := by
      have h0 := (avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) 0 (Or.inl rfl)).1
      simp only [show (0 : ℕ) < q by omega, ↓reduceDIte, WPoly.eval_neg, WPoly.eval_add _ _ θ hsq hcq,
        WPoly.eval_widenJ, WPoly.eval_mul _ _ θ hsq hcq]
      have hd1 : (zShrink hle_q prev.Uφ 0).dPhi.eval (θ : ℂ) φ s c = 0 := by
        simp [prev, zShrink, h0, WPoly.eval, WPoly.dPhi, WPoly.shrink, WPoly.zero]
      have hd2 : ((prev.Uφ 0).dS hR_prev hlt_prev).eval (θ : ℂ) φ s c = 0 := by
        have h0fn : ∀ n j, (fun z => (prev.Uφ 0).coeff n j z c) = fun _ => 0 := fun n j => funext fun z => by
          rw [show prev.Uφ 0 = WPoly.zero s₀ c₀ (radQ R₀ (q - 1)) 0 from h0]; rfl
        simp [WPoly.eval, WPoly.dS, h0fn, deriv_const]
      rw [hd1, hd2]; ring
    rw [hp0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_lt : p < q := (Finset.mem_Ico.mp hp).2
    have hqp_le : q - p ≤ q - 1 := by have := (Finset.mem_Ico.mp hp).1; omega
    simp only [hp_lt, ↓reduceDIte, WPoly.eval_neg, WPoly.eval_add _ _ θ hsq hcq, WPoly.eval_widenJ,
      WPoly.eval_mul _ _ θ hsq hcq, WPoly.eval_shrink]
    have hmp := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) p (by omega)
    have hmqp := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) (q - p) hqp_le
    have hsh_dphi : (zShrink hle_q prev.Uφ p).dPhi.eval (θ : ℂ) φ s c = (prev.Uφ p).dPhi.eval (θ : ℂ) φ s c := rfl
    rw [hsh_dphi]
    dsimp only [prev, D, dS67]
    rw [← (wpoly_eval_congr_coeff hmp.1 _ _ _ _).2.2]
    rw [← wpoly_dS_eval_congr_coeff (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
          hR_prev hlt_prev hmp.1]
    rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) (q - p) _ _ _ _).1,
        (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) (q - p) _ _ _ _).2]
    rw [← congrFun (congrFun (congrFun (congrFun hmqp.2.2.1 0) 0) s) c,
        ← congrFun (congrFun (congrFun (congrFun hmqp.2.2.2 0) 0) s) c]
  rw [hsplit0]; ring

/-- Exact homological equation for `Us q` (`1 ≤ q ≤ 6`) expressed directly in terms of `D6`! -/
lemma avgStage_homological_s {q : ℕ} (hq1 : 1 ≤ q) (hq6 : q ≤ 6)
    (θ : ℝ) (φ : ℂ) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) (radQ R₀ 7)) (hc : c ∈ ball (c₀ : ℂ) (radQ R₀ 7)) :
    let D := D6 N hs₀ hR₀ hR₀_le h v₂
    (D.Us q).evalDTheta (θ : ℂ) φ s c + (2 * (N : ℂ) + s) * (D.Us q).dPhi.eval (θ : ℂ) φ s c +
      (D.As q).coeff 0 0 s c =
    (∑ m ∈ Finset.range q, ∑ a ∈ Finset.range (m + 1),
      (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
        (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
        (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) (q - 1)).eval (θ : ℂ) φ s c) +
    (if 2 ≤ q then ∑ b ∈ Finset.range (q - 1),
      (1 / (b.factorial : ℂ)) *
        (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
        (zPow D.Us b (q - 2)).eval (θ : ℂ) φ s c
     else 0) -
    ∑ p ∈ Finset.Ico 1 q,
      ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
       (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c) := by
  intro D
  have hs6 : s ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hc6 : c ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  have hsq : s ∈ ball (s₀ : ℂ) (radQ R₀ q) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hcq : c ∈ ball (c₀ : ℂ) (radQ R₀ q) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  have hle_q : radQ R₀ q ≤ radQ R₀ (q - 1) := radQ_anti hR₀ (by omega)
  have hR_prev : 0 < radQ R₀ (q - 1) := radQ_pos hR₀ (by omega)
  have hlt_prev : radQ R₀ q < radQ R₀ (q - 1) := radQ_strictAnti hR₀ (by omega)
  have hmono_q := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ hq6 (by omega) q (le_refl q)
  let prev := avgStage N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega)
  let Bq_s := computeBs hR₀ h v₂ q hq1 hq6 prev
  let Uq_s := Bq_s.solveL N hs₀ ((radQ_le_R₀ hR₀ q).trans hR₀_le) hq6
  have hDq_eq : ((avgStage N hs₀ hR₀ hR₀_le h v₂ q hq6).Us q).coeff = Uq_s.coeff ∧
      ((avgStage N hs₀ hR₀ hR₀_le h v₂ q hq6).As q).coeff = Bq_s.mean.coeff := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    dsimp only [avgStage, avgStep, Uq_s, Bq_s, prev]
    simp only [lt_irrefl, ↓reduceIte, ↓reduceDIte]
    exact ⟨rfl, rfl⟩
  have hUs_c : (D.Us q).coeff = Uq_s.coeff := hmono_q.2.1.trans hDq_eq.1
  have hAs_c : (D.As q).coeff = Bq_s.mean.coeff := hmono_q.2.2.2.trans hDq_eq.2
  have hhom := WPoly.eval_solveL_homological N hs₀ ((radQ_le_R₀ hR₀ q).trans hR₀_le) hq6 Bq_s θ φ hsq hcq
  have hhom' : Uq_s.evalDTheta (θ : ℂ) φ s c + (2 * (N : ℂ) + s) * Uq_s.dPhi.eval (θ : ℂ) φ s c +
      Bq_s.mean.eval (θ : ℂ) φ s c = Bq_s.eval (θ : ℂ) φ s c := by
    dsimp only [Uq_s]; linear_combination hhom
  rw [(wpoly_eval_congr_coeff hUs_c _ _ _ _).2.1, (wpoly_eval_congr_coeff hUs_c _ _ _ _).2.2]
  have hAs_eval : (D.As q).coeff 0 0 s c = Bq_s.mean.eval (θ : ℂ) φ s c := by
    rw [WPoly.eval_mean, hAs_c]; simp [WPoly.mean]
  rw [hAs_eval, hhom']
  unfold Bq_s computeBs
  rw [WPoly.eval_add _ _ θ hsq hcq, WPoly.eval_add _ _ θ hsq hcq]
  have hcoeff_prev_Uφ : ∀ k ≤ q - 1, (zShrink hle_q prev.Uφ k).coeff = (D.Uφ k).coeff :=
    fun k hk => ((avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) k hk).1).symm
  have hcoeff_prev_Us : ∀ k ≤ q - 1, (zShrink hle_q prev.Us k).coeff = (D.Us k).coeff :=
    fun k hk => ((avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) k hk).2.1).symm
  have hp1 : (computeBs1 hR₀ h q hq1 hq6 prev).eval (θ : ℂ) φ s c =
      ∑ m ∈ Finset.range q, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) (q - 1)).eval (θ : ℂ) φ s c := by
    unfold computeBs1
    rw [eval_wpolySumRange q _ θ hsq hcq]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_lt : m < q := Finset.mem_range.mp hm
    rw [eval_wpolySumRange (m + 1) _ θ hsq hcq]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [hm_lt, ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hsq hcq,
      WPoly.eval_smul, WPoly.eval_shrink]
    have hfac_c : ((1 / ((a.factorial * (m - a).factorial : ℕ) : ℝ) : ℝ) : ℂ) =
        1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ) := by push_cast; rfl
    rw [hfac_c]
    have hiter_eq : (iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) (by
        have : ((m - a : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (show m - a ≤ 5 by omega)
        nlinarith) h)).eval (θ : ℂ) φ s c =
        (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c :=
      iterDS_eval_congr (R₀ / 12) (by positivity) (by omega : m - a = min (m - a) 5) _ _ a h _ _ _ _
    rw [hiter_eq]
    congr 1
    exact eval_zMul_congr_coeff _ _ _ _ θ
      (eval_zPow_congr_coeff _ _ hcoeff_prev_Uφ a θ hsq hcq hs6 hc6)
      (eval_zPow_congr_coeff _ _ hcoeff_prev_Us (m - a) θ hsq hcq hs6 hc6)
      hsq hcq hs6 hc6 (q - 1) (le_refl _)
  have hp2 : (computeBs2 hR₀ v₂ q hq1 hq6 prev).eval (θ : ℂ) φ s c =
      if 2 ≤ q then ∑ b ∈ Finset.range (q - 1),
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          (zPow D.Us b (q - 2)).eval (θ : ℂ) φ s c
      else 0 := by
    unfold computeBs2
    split_ifs with hq2
    · rw [eval_wpolySumRange (q - 1) _ θ hsq hcq]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_lt : b < q - 1 := Finset.mem_range.mp hb
      simp only [hb_lt, ↓reduceDIte, WPoly.eval_widenJ, WPoly.eval_mul _ _ θ hsq hcq,
        WPoly.eval_smul, WPoly.eval_shrink]
      have hfac_c : ((1 / (b.factorial : ℝ) : ℝ) : ℂ) = 1 / (b.factorial : ℂ) := by push_cast; rfl
      rw [hfac_c]
      have hiter_eq : (iterDS (R₀ / 12) (by positivity) b (by
          have : (b : ℝ) ≤ 4 := by exact_mod_cast (show b ≤ 4 by omega)
          nlinarith) v₂).eval (θ : ℂ) φ s c =
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c :=
        iterDS_eval_congr (R₀ / 12) (by positivity) (by omega : b = min b 5) _ _ 0 v₂ _ _ _ _
      rw [hiter_eq]
      congr 1
      exact eval_zPow_congr_coeff _ _ hcoeff_prev_Us b θ hsq hcq hs6 hc6 (q - 2) (by omega)
    · exact WPoly.eval_zero _ _ _ _
  have hp3 : (computeBs3 hR₀ q hq1 hq6 prev).eval (θ : ℂ) φ s c =
      - ∑ p ∈ Finset.Ico 1 q,
        ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
         (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c) := by
    unfold computeBs3
    rw [eval_wpolySumRange q _ θ hsq hcq]
    have hrange : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hp0 : (if hp : (0 : ℕ) < q then
        ((((zShrink hle_q prev.Us 0).dPhi.mul ((prev.Aφ (q - 0)).shrink hle_q)).widenJ (by omega : 0 + 0 ≤ q)).add
          ((((prev.Us 0).dS hR_prev hlt_prev).mul ((prev.As (q - 0)).shrink hle_q)).widenJ (by omega : 0 + 0 ≤ q))).neg
      else WPoly.zero s₀ c₀ (radQ R₀ q) q).eval (θ : ℂ) φ s c = 0 := by
      have h0 := (avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) 0 (Or.inl rfl)).2.1
      simp only [show (0 : ℕ) < q by omega, ↓reduceDIte, WPoly.eval_neg, WPoly.eval_add _ _ θ hsq hcq,
        WPoly.eval_widenJ, WPoly.eval_mul _ _ θ hsq hcq]
      have hd1 : (zShrink hle_q prev.Us 0).dPhi.eval (θ : ℂ) φ s c = 0 := by
        simp [prev, zShrink, h0, WPoly.eval, WPoly.dPhi, WPoly.shrink, WPoly.zero]
      have hd2 : ((prev.Us 0).dS hR_prev hlt_prev).eval (θ : ℂ) φ s c = 0 := by
        have h0fn : ∀ n j, (fun z => (prev.Us 0).coeff n j z c) = fun _ => 0 := fun n j => funext fun z => by
          rw [show prev.Us 0 = WPoly.zero s₀ c₀ (radQ R₀ (q - 1)) 0 from h0]; rfl
        simp [WPoly.eval, WPoly.dS, h0fn, deriv_const]
      rw [hd1, hd2]; ring
    rw [hp0, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_lt : p < q := (Finset.mem_Ico.mp hp).2
    have hqp_le : q - p ≤ q - 1 := by have := (Finset.mem_Ico.mp hp).1; omega
    simp only [hp_lt, ↓reduceDIte, WPoly.eval_neg, WPoly.eval_add _ _ θ hsq hcq, WPoly.eval_widenJ,
      WPoly.eval_mul _ _ θ hsq hcq, WPoly.eval_shrink]
    have hmp := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) p (by omega)
    have hmqp := avgStage_coeff_mono N hs₀ hR₀ hR₀_le h v₂ (show q - 1 ≤ 6 by omega) (by omega) (q - p) hqp_le
    have hsh_dphi : (zShrink hle_q prev.Us p).dPhi.eval (θ : ℂ) φ s c = (prev.Us p).dPhi.eval (θ : ℂ) φ s c := rfl
    rw [hsh_dphi]
    dsimp only [prev, D, dS67]
    rw [← (wpoly_eval_congr_coeff hmp.2.1 _ _ _ _).2.2]
    rw [← wpoly_dS_eval_congr_coeff (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
          hR_prev hlt_prev hmp.2.1]
    rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) (q - p) _ _ _ _).1,
        (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ (q - 1) (by omega) (q - p) _ _ _ _).2]
    rw [← congrFun (congrFun (congrFun (congrFun hmqp.2.2.1 0) 0) s) c,
        ← congrFun (congrFun (congrFun (congrFun hmqp.2.2.2 0) 0) s) c]
  rw [hp1, hp2, hp3]; ring

/-! ### 2. Exact `O(η^7)` Defect Identities & Holomorphic Bounds -/

/-- Pure finite-sum algebra: for any `f : ℕ → ℕ → ℂ`,
`∑_{p=1}^6 ∑_{r=1}^6 f p r - ∑_{q=1}^6 ∑_{p=1}^{q-1} f p (q - p) = ∑_{p=1}^6 ∑_{r=1}^6 [if 7 ≤ p + r then f p r else 0]`! -/
private lemma sum_Icc6_sub_diag (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6, f p r) -
      (∑ q ∈ Finset.Icc 1 6, ∑ p ∈ Finset.Ico 1 q, f p (q - p)) =
    ∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6, if 7 ≤ p + r then f p r else 0 := by
  have h1 : (∑ q ∈ Finset.Icc 1 6, ∑ p ∈ Finset.Ico 1 q, f p (q - p)) =
      ∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6, if p + r ≤ 6 then f p r else 0 := by
    -- Both sides are just concrete finite sums over 1..6; expand via decide/ring!
    have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
    have hIco1 : Finset.Ico 1 1 = ∅ := by decide
    have hIco2 : Finset.Ico 1 2 = {1} := by decide
    have hIco3 : Finset.Ico 1 3 = {1, 2} := by decide
    have hIco4 : Finset.Ico 1 4 = {1, 2, 3} := by decide
    have hIco5 : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
    have hIco6 : Finset.Ico 1 6 = {1, 2, 3, 4, 5} := by decide
    rw [hIcc]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hIco1, hIco2, hIco3, hIco4, hIco5, hIco6, Finset.sum_empty,
      OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceLeDiff, ↓reduceIte, add_zero, zero_add]
    ring
  rw [h1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hpr : 7 ≤ p + r
  · have hnot : ¬(p + r ≤ 6) := by omega
    simp [hpr, hnot]
  · have hle : p + r ≤ 6 := by omega
    simp [hpr, hle]

/-- Exact algebraic cancellation for `defPhi`: equals `- ∑_{p+r ≥ 7} (∂_φ U_p^φ A_r^φ + ∂_s U_p^φ A_r^s)`! -/
lemma defPhi_eq_tail (θ : ℝ) (φ : ℂ) {s c : ℂ}
    (hs : s ∈ ball (s₀ : ℂ) (radQ R₀ 7)) (hc : c ∈ ball (c₀ : ℂ) (radQ R₀ 7)) :
    let D := D6 N hs₀ hR₀ hR₀_le h v₂
    defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c =
      - ∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
          if 7 ≤ p + r then
            ((D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
             (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c)
          else 0 := by
  intro D
  have hsum_hom :
      (∑ q ∈ Finset.Icc 1 6, (D.Uφ q).evalDTheta (θ : ℂ) φ s c) +
      (2 * (N : ℂ) + s) * (∑ q ∈ Finset.Icc 1 6, (D.Uφ q).dPhi.eval (θ : ℂ) φ s c) +
      (∑ q ∈ Finset.Icc 1 6, (D.Aφ q).coeff 0 0 s c) =
      (∑ q ∈ Finset.Icc 1 6, (D.Us q).eval (θ : ℂ) φ s c) -
      (∑ q ∈ Finset.Icc 1 6, ∑ p ∈ Finset.Ico 1 q,
        ((D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
         (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c)) := by
    have h0 := Finset.sum_congr rfl fun q hq =>
      avgStage_homological_phi N hs₀ hR₀ hR₀_le h v₂ (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 θ φ hs hc
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h0
    exact h0
  have hdef_rw : defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c =
      (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c -
        (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          (2 * (N : ℂ) + s) * dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          Bphi N hs₀ hR₀ hR₀_le h v₂ s c)) -
      (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * Bphi N hs₀ hR₀ hR₀_le h v₂ s c +
       dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * Bs N hs₀ hR₀ hR₀_le h v₂ s c) := by
    unfold defPhi; ring
  rw [hdef_rw]
  unfold deltaS dθDeltaPhi dφDeltaPhi dsDeltaPhi Bphi Bs
  have hprod : (∑ p ∈ Finset.Icc 1 6, (D.Uφ p).dPhi.eval (θ : ℂ) φ s c) *
        (∑ r ∈ Finset.Icc 1 6, (D.Aφ r).coeff 0 0 s c) +
      (∑ p ∈ Finset.Icc 1 6, (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c) *
        (∑ r ∈ Finset.Icc 1 6, (D.As r).coeff 0 0 s c) =
      ∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
        ((D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
         (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => (Finset.sum_add_distrib).symm
  have hdiag := sum_Icc6_sub_diag fun p r =>
    (D.Uφ p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
    (dS67 hR₀ (D.Uφ p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c
  dsimp only [D] at hsum_hom hprod hdiag ⊢
  rw [hsum_hom, hprod]
  linear_combination -hdiag

end Defect

section UniformDefectBounds

variable {s₀ c₀ R₀ : ℝ}
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)

/-- **Uniform-in-`N` `O(η^7)` holomorphic bound on `defPhi`**! -/
theorem norm_defectPhi_le {C_h C_v δ_φ : ℝ}
    (hCh : 0 ≤ C_h) (hCv : 0 ≤ C_v) (hδ : 0 ≤ δ_φ) :
    ∃ C_phi : ℝ, 0 ≤ C_phi ∧
      ∀ (N : ℕ) (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) {η : ℝ},
        0 ≤ η → η ≤ 1 → h.wnorm ≤ C_h * η → v₂.wnorm ≤ C_v * η ^ 2 →
        ∀ (θ : ℝ) {φ s c : ℂ}, |φ.im| ≤ δ_φ →
          s ∈ ball (s₀ : ℂ) (radQ R₀ 7) → c ∈ ball (c₀ : ℂ) (radQ R₀ 7) →
          ‖defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_phi * η ^ 7 := by
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hCh hCv 6 (by omega)
  let E := Real.exp (12 * δ_φ)
  let step := R₀ / 12
  have hstep : 0 < step := by dsimp only [step]; positivity
  refine ⟨36 * E * (12 + 1 / step) * C6 ^ 2, by positivity,
    fun N h v₂ η hη0 hη1 hh_bd hv_bd θ φ s c hφ hs hc => ?_⟩
  have hC6 := hC6_all N h v₂ hη0 hh_bd hv_bd
  rw [defPhi_eq_tail N hs₀ hR₀ hR₀_le h v₂ θ φ hs hc, norm_neg]
  have hs6 : s ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hc6 : c ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Finset.Icc 1 6, ‖∑ r ∈ Finset.Icc 1 6, _‖
      ≤ ∑ _p ∈ Finset.Icc 1 6, (6 * (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7)) := by
        refine Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
        have hp6 : p ≤ 6 := (Finset.mem_Icc.mp hp).2
        calc ∑ r ∈ Finset.Icc 1 6, ‖_‖
            ≤ ∑ _r ∈ Finset.Icc 1 6, (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7) := by
              refine Finset.sum_le_sum fun r hr => ?_
              split_ifs with hpr
              · refine (norm_add_le _ _).trans ?_
                have hE_p : Real.exp (2 * (p : ℝ) * δ_φ) ≤ E :=
                  Real.exp_le_exp.mpr (by
                    have : (p : ℝ) ≤ 6 := by exact_mod_cast hp6
                    nlinarith)
                have hdφ : ‖((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p).dPhi.eval (θ : ℂ) φ s c‖ ≤
                    E * (12 * C6 * η ^ p) := by
                  have h1 := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p).dPhi hδ θ hφ hs6 hc6
                  have h2 := ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p).wnorm_dPhi_le
                  have h3 := (hC6 p).1
                  have hp12 : 2 * (p : ℝ) ≤ 12 := by
                    have hp_r : (p : ℝ) ≤ 6 := by exact_mod_cast hp6
                    linarith
                  calc _ ≤ Real.exp (2 * (p : ℝ) * δ_φ) * (2 * (p : ℝ) * (C6 * η ^ p)) :=
                        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity))
                    _ ≤ E * (12 * (C6 * η ^ p)) := by gcongr
                    _ = E * (12 * C6 * η ^ p) := by ring
                have hds : ‖(dS67 hR₀ ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p)).eval (θ : ℂ) φ s c‖ ≤
                    E * ((1 / step) * C6 * η ^ p) := by
                  have h1 := WPoly.norm_eval_le (dS67 hR₀ ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p)) hδ θ hφ hs hc
                  have h2 := ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ p).wnorm_dS_le (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
                  rw [radQ_sub_succ R₀ 6] at h2
                  have h3 := (hC6 p).1
                  calc _ ≤ Real.exp (2 * (p : ℝ) * δ_φ) * (C6 * η ^ p / step) :=
                        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (div_le_div_of_nonneg_right h3 hstep.le)) (by positivity))
                    _ ≤ E * ((1 / step) * C6 * η ^ p) := by
                        rw [div_eq_mul_inv, show (1 / step) * C6 * η ^ p = C6 * η ^ p * step⁻¹ by ring]
                        exact mul_le_mul_of_nonneg_right hE_p (by positivity)
                have hAφ_bd : ‖((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ r).coeff 0 0 s c‖ ≤ C6 * η ^ r := by
                  have h1 := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ r) hδ θ hφ hs6 hc6
                  rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) r _ _ _ _).1] at h1
                  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
                  exact h1.trans (hC6 r).2.2.1
                have hAs_bd : ‖((D6 N hs₀ hR₀ hR₀_le h v₂).As r).coeff 0 0 s c‖ ≤ C6 * η ^ r := by
                  have h1 := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).As r) hδ θ hφ hs6 hc6
                  rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) r _ _ _ _).2] at h1
                  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
                  exact h1.trans (hC6 r).2.2.2
                have hη_pow : η ^ p * η ^ r ≤ η ^ 7 := by
                  rw [← pow_add]; exact pow_le_pow_of_le_one hη0 hη1 hpr
                rw [norm_mul, norm_mul]
                calc _ ≤ (E * (12 * C6 * η ^ p)) * (C6 * η ^ r) + (E * ((1 / step) * C6 * η ^ p)) * (C6 * η ^ r) :=
                      add_le_add (mul_le_mul hdφ hAφ_bd (norm_nonneg _) (by positivity))
                        (mul_le_mul hds hAs_bd (norm_nonneg _) (by positivity))
                  _ = E * (12 + 1 / step) * C6 ^ 2 * (η ^ p * η ^ r) := by ring
                  _ ≤ E * (12 + 1 / step) * C6 ^ 2 * η ^ 7 :=
                      mul_le_mul_of_nonneg_left hη_pow (by positivity)
              · rw [norm_zero]; positivity
          _ = 6 * (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7) := by
              rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
    _ = 36 * E * (12 + 1 / step) * C6 ^ 2 * η ^ 7 := by
        rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring

set_option maxHeartbeats 800000 in
/-- **Uniform-in-`N` `O(η^7)` holomorphic bound on `defS`**!
Combines the 1D Cauchy Taylor remainders (`d = 6` for `h`, `d = 5` for `v₂`), the omitted
high-degree `z`-monomials (`k ≥ 6` for `h`, `k ≥ 5` for `v₂`), and the `p + r ≥ 7` cross terms! -/
theorem norm_defectS_le {C_h C_v δ_φ : ℝ}
    (hCh : 0 ≤ C_h) (hCv : 0 ≤ C_v) (hδ : 0 ≤ δ_φ) :
    ∃ (C_s η_max : ℝ), 0 ≤ C_s ∧ 0 < η_max ∧
      ∀ (N : ℕ) (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) {η : ℝ},
        0 < η → η ≤ η_max → h.wnorm ≤ C_h * η → v₂.wnorm ≤ C_v * η ^ 2 →
        ∀ (θ : ℝ) {φ s c : ℂ}, |φ.im| ≤ δ_φ →
          s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
          ‖defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_s * η ^ 7 := by
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hCh hCv 6 (by omega)
  let step : ℝ := R₀ / 12
  have hstep : 0 < step := by dsimp only [step]; positivity
  let invS : ℝ := max 1 (1 / step)
  have hinvS1 : 1 ≤ invS := le_max_left _ _
  have hinvS_ge : 1 / step ≤ invS := le_max_right _ _
  let E : ℝ := Real.exp (12 * δ_φ)
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  let C_Δ : ℝ := 6 * E * C6
  have hCΔ_pos : 0 < C_Δ := by dsimp only [C_Δ]; positivity
  let η_max : ℝ := min 1 (step / (2 * C_Δ))
  have hηmax_pos : 0 < η_max := lt_min zero_lt_one (by positivity)
  let K_rem_h : ℝ := 2 * Real.exp (2 * (δ_φ + step)) * C_h * (C_Δ / step) ^ 6
  let K_rem_v : ℝ := 2 * C_v * (C_Δ / step) ^ 5
  let K_tail_h : ℝ := 36 * 31 * (Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h) * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5)
  let K_tail_v : ℝ := 5 * 25 * (invS ^ 4 * C_v) * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4)
  let K_cross : ℝ := 36 * E * (12 + 1 / step) * C6 ^ 2
  refine ⟨K_rem_h + K_rem_v + K_tail_h + K_tail_v + K_cross, η_max, by positivity, hηmax_pos, ?_⟩
  intro N h v₂ η hη0 hη_le hh_bd hv_bd θ φ s c hφ hs8 hc8
  have hη1 : η ≤ 1 := hη_le.trans (min_le_left _ _)
  have hC6 := hC6_all N h v₂ hη0.le hh_bd hv_bd
  let D := D6 N hs₀ hR₀ hR₀_le h v₂
  have hΔ_bd : ∀ (θ' : ℝ) {φ' s' c' : ℂ}, |φ'.im| ≤ δ_φ →
      s' ∈ ball (s₀ : ℂ) (radQ R₀ 7) → c' ∈ ball (c₀ : ℂ) (radQ R₀ 7) →
      ‖deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ' : ℂ) φ' s' c'‖ ≤ C_Δ * η ∧
      ‖deltaS N hs₀ hR₀ hR₀_le h v₂ (θ' : ℂ) φ' s' c'‖ ≤ C_Δ * η := by
    intro θ' φ' s' c' hφ' hs' hc'
    have hs6' : s' ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs'
    have hc6' : c' ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc'
    constructor
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 1 6, ‖(D.Uφ q).eval (θ' : ℂ) φ' s' c'‖
          ≤ ∑ _q ∈ Finset.Icc 1 6, (E * C6 * η) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
            have h1 := WPoly.norm_eval_le (D.Uφ q) hδ θ' hφ' hs6' hc6'
            have hE_q : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
              Real.exp_le_exp.mpr (by
                have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
                nlinarith)
            have hη_q : η ^ q ≤ η := by
              simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
            calc _ ≤ E * (C6 * η ^ q) :=
                  h1.trans (mul_le_mul hE_q (hC6 q).1 (WPoly.wnorm_nonneg _) (by positivity))
              _ ≤ E * (C6 * η) := by gcongr
              _ = E * C6 * η := by ring
        _ = C_Δ * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_Δ]; ring
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 1 6, ‖(D.Us q).eval (θ' : ℂ) φ' s' c'‖
          ≤ ∑ _q ∈ Finset.Icc 1 6, (E * C6 * η) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
            have h1 := WPoly.norm_eval_le (D.Us q) hδ θ' hφ' hs6' hc6'
            have hE_q : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
              Real.exp_le_exp.mpr (by
                have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
                nlinarith)
            have hη_q : η ^ q ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
            calc _ ≤ E * (C6 * η ^ q) :=
                  h1.trans (mul_le_mul hE_q (hC6 q).2.1 (WPoly.wnorm_nonneg _) (by positivity))
              _ ≤ E * (C6 * η) := by gcongr
              _ = E * C6 * η := by ring
        _ = C_Δ * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_Δ]; ring
  have hs7 : s ∈ ball (s₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs8
  have hc7 : c ∈ ball (c₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc8
  have hs6 : s ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs7
  have hc6 : c ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc7
  have hs5 : s ∈ ball (s₀ : ℂ) (radQ R₀ 5) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs6
  have hc5 : c ∈ ball (c₀ : ℂ) (radQ R₀ 5) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc6
  set Δφ := deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c
  set Δs := deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c
  have ⟨hΔφ_le, hΔs_le⟩ := hΔ_bd θ hφ hs7 hc7
  let R_t : ℝ := step / (C_Δ * η)
  have hRt_ge2 : 2 ≤ R_t := by
    dsimp only [R_t]
    rw [le_div_iff₀ (by positivity)]
    have hle' : η ≤ step / (2 * C_Δ) := hη_le.trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 2 * C_Δ)).mp hle'
    linarith
  have hRt_pos : 0 < R_t := by linarith
  -- Line s + z * Δs stays in ball s₀ (radQ R₀ 7) ⊆ ball s₀ (radQ R₀ 5) for z ∈ ball 0 R_t!
  have hs_line7 : ∀ z ∈ ball (0 : ℂ) R_t, s + z * Δs ∈ ball (s₀ : ℂ) (radQ R₀ 7) := fun z hz => by
    have hz_lt : ‖z‖ < R_t := by simpa [mem_ball, dist_eq_norm] using hz
    have hzd : ‖z * Δs‖ < step := by
      rw [norm_mul]
      calc ‖z‖ * ‖Δs‖ ≤ ‖z‖ * (C_Δ * η) := mul_le_mul_of_nonneg_left hΔs_le (norm_nonneg _)
        _ < R_t * (C_Δ * η) := mul_lt_mul_of_pos_right hz_lt (by positivity)
        _ = step := div_mul_cancel₀ step (by positivity)
    rw [mem_ball, dist_eq_norm] at hs8 ⊢
    have htri : ‖s + z * Δs - (s₀ : ℂ)‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖z * Δs‖ := by
      simpa [add_sub_right_comm] using norm_add_le (s - (s₀ : ℂ)) (z * Δs)
    have hgap : radQ R₀ 8 + step = radQ R₀ 7 := by dsimp only [step]; unfold radQ; push_cast; ring
    linarith
  have hφ_line : ∀ z ∈ ball (0 : ℂ) R_t, |(φ + z * Δφ).im| ≤ δ_φ + step := fun z hz => by
    have hz_lt : ‖z‖ < R_t := by simpa [mem_ball, dist_eq_norm] using hz
    have hzd : ‖z * Δφ‖ ≤ step := by
      rw [norm_mul]
      calc ‖z‖ * ‖Δφ‖ ≤ R_t * (C_Δ * η) := mul_le_mul hz_lt.le hΔφ_le (norm_nonneg _) hRt_pos.le
        _ = step := div_mul_cancel₀ step (by positivity)
    calc |(φ + z * Δφ).im| = |φ.im + (z * Δφ).im| := by simp
      _ ≤ |φ.im| + |(z * Δφ).im| := abs_add_le _ _
      _ ≤ δ_φ + ‖z * Δφ‖ := add_le_add hφ (Complex.abs_im_le_norm _)
      _ ≤ δ_φ + step := by linarith
  -- 1. 1D Cauchy Taylor remainder for h (d = 6)!
  let gh : ℂ → ℂ := fun z => h.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c
  have hrad7_lt : radQ R₀ 7 < R₀ := by unfold radQ; linarith
  have hgh_diff : DifferentiableOn ℂ gh (ball 0 R_t) := fun z hz =>
    (hasDerivAt_eval_line h hR₀ hrad7_lt θ φ s c Δφ Δs hRt_pos
      hc7 hs_line7 z hz).differentiableAt.differentiableWithinAt
  have hgh_bd : ∀ z ∈ ball (0 : ℂ) R_t, ‖gh z‖ ≤ Real.exp (2 * (δ_φ + step)) * C_h * η := fun z hz => by
    have h1 := WPoly.norm_eval_le h (by positivity : 0 ≤ δ_φ + step) θ (hφ_line z hz)
      (ball_subset_ball (radQ_le_R₀ hR₀ 7) (hs_line7 z hz)) (ball_subset_ball (radQ_le_R₀ hR₀ 7) hc7)
    calc ‖gh z‖ ≤ Real.exp (2 * ((1 : ℕ) : ℝ) * (δ_φ + step)) * h.wnorm := h1
      _ ≤ Real.exp (2 * (δ_φ + step)) * (C_h * η) := by
          simp only [Nat.cast_one, mul_one]; exact mul_le_mul_of_nonneg_left hh_bd (by positivity)
      _ = Real.exp (2 * (δ_φ + step)) * C_h * η := by ring
  have hrem_h_bd : ‖gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ)‖ ≤
      K_rem_h * η ^ 7 := by
    refine (norm_taylor_remainder_le hRt_ge2 (by positivity) hgh_diff hgh_bd 6).trans ?_
    dsimp only [K_rem_h, R_t]
    have hcalc : 2 * (Real.exp (2 * (δ_φ + step)) * C_h * η) / (step / (C_Δ * η)) ^ 6 =
        2 * Real.exp (2 * (δ_φ + step)) * C_h * (C_Δ / step) ^ 6 * η ^ 7 := by
      field_simp [hstep.ne', hCΔ_pos.ne', hη0.ne']
    exact le_of_eq hcalc
  -- 2. 1D Cauchy Taylor remainder for v₂ (d = 5)!
  let gv : ℂ → ℂ := fun z => v₂.eval (θ : ℂ) (φ + z * Δφ) (s + z * Δs) c
  have hgv_diff : DifferentiableOn ℂ gv (ball 0 R_t) := fun z hz =>
    (hasDerivAt_eval_line v₂ hR₀ hrad7_lt θ φ s c Δφ Δs hRt_pos
      hc7 hs_line7 z hz).differentiableAt.differentiableWithinAt
  have hgv_bd : ∀ z ∈ ball (0 : ℂ) R_t, ‖gv z‖ ≤ C_v * η ^ 2 := fun z hz => by
    have h1 := WPoly.norm_eval_le v₂ (by positivity : 0 ≤ δ_φ + step) θ (hφ_line z hz)
      (ball_subset_ball (radQ_le_R₀ hR₀ 7) (hs_line7 z hz)) (ball_subset_ball (radQ_le_R₀ hR₀ 7) hc7)
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
    exact h1.trans hv_bd
  have hrem_v_bd : ‖gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ)‖ ≤
      K_rem_v * η ^ 7 := by
    refine (norm_taylor_remainder_le hRt_ge2 (by positivity) hgv_diff hgv_bd 5).trans ?_
    dsimp only [K_rem_v, R_t]
    have hcalc : 2 * (C_v * η ^ 2) / (step / (C_Δ * η)) ^ 5 =
        2 * C_v * (C_Δ / step) ^ 5 * η ^ 7 := by
      field_simp [hstep.ne', hCΔ_pos.ne', hη0.ne']
    exact le_of_eq hcalc
  -- Express iteratedDeriv m gh 0 / m! and iteratedDeriv b gv 0 / b! via iteratedDeriv_eval_line!
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R_t := mem_ball_self hRt_pos
  have hD_vanish_Uφ : ∀ k > 6, ∀ θ' φ' s' c', (D.Uφ k).eval θ' φ' s' c' = 0 := fun k hk _ _ _ _ => by
    rw [(avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) k (Or.inr hk)).1, WPoly.eval_zero]
  have hD_vanish_Us : ∀ k > 6, ∀ θ' φ' s' c', (D.Us k).eval θ' φ' s' c' = 0 := fun k hk _ _ _ _ => by
    rw [(avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) k (Or.inr hk)).2.1, WPoly.eval_zero]
  have hD_zero_Uφ : ∀ θ' φ' s' c', (D.Uφ 0).eval θ' φ' s' c' = 0 := fun _ _ _ _ => by
    rw [(avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) 0 (Or.inl rfl)).1, WPoly.eval_zero]
  have hD_zero_Us : ∀ θ' φ' s' c', (D.Us 0).eval θ' φ' s' c' = 0 := fun _ _ _ _ => by
    rw [(avgStage_zero_support N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) 0 (Or.inl rfl)).2.1, WPoly.eval_zero]
  have hΔφ_eq_zEval : Δφ = zEvalPoly D.Uφ 6 (θ : ℂ) φ s c := by
    unfold zEvalPoly
    have hr : Finset.range 7 = insert 0 (Finset.Icc 1 6) := by decide
    rw [hr, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 6), hD_zero_Uφ, zero_add]; rfl
  have hΔs_eq_zEval : Δs = zEvalPoly D.Us 6 (θ : ℂ) φ s c := by
    unfold zEvalPoly
    have hr : Finset.range 7 = insert 0 (Finset.Icc 1 6) := by decide
    rw [hr, Finset.sum_insert (by decide : (0 : ℕ) ∉ Finset.Icc 1 6), hD_zero_Us, zero_add]; rfl
  -- Expand gh Taylor polynomial (m < 6) into k < 6 (canceled!) + k ≥ 6 (Tail_h)!
  have hgh_poly : ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ) =
      (∑ q ∈ Finset.Icc 1 6, ∑ m ∈ Finset.range q, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) (q - 1)).eval (θ : ℂ) φ s c) +
      (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) := by
    have hterm_m : ∀ m ∈ Finset.range 6,
        iteratedDeriv m gh 0 / (m.factorial : ℂ) =
        ∑ a ∈ Finset.range (m + 1),
          (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
            (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
            (∑ k ∈ Finset.range 6, (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c +
             ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) := by
      intro m hm
      have hm5 : m ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmk : (m : ℝ) * (R₀ / 12) < R₀ := by
        have hm_r : (m : ℝ) ≤ 5 := by exact_mod_cast hm5
        nlinarith
      have hsub_m : radQ R₀ 7 ≤ R₀ - (m : ℝ) * (R₀ / 12) := by
        have : (m : ℝ) ≤ 7 := by exact_mod_cast (show m ≤ 7 by omega)
        unfold radQ; nlinarith
      have hderiv := iteratedDeriv_eval_line (R₀ / 12) (by positivity) m hmk h θ φ s c Δφ Δs hRt_pos
        (ball_subset_ball hsub_m hc7) (fun z hz => ball_subset_ball hsub_m (hs_line7 z hz)) 0 h0_mem
      rw [hderiv, Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [zero_mul, add_zero]
      -- Combine choose(m, a) / m! = 1 / (a! * (m - a)!)!
      have hch : (m.choose a : ℂ) / (m.factorial : ℂ) = 1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial ha_le
        have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have ha_ne : ((a.factorial * (m - a).factorial : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (m - a)))
        rw [div_eq_div_iff hm_ne ha_ne, one_mul, Nat.cast_mul, ← mul_assoc]
        exact_mod_cast hnat
      -- Express Δφ^a * Δs^(m - a) as ∑_{k=0}^{6m} (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval!
      have hpow_eq : Δφ ^ a * Δs ^ (m - a) =
          ∑ k ∈ Finset.range (6 * m + 1), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c := by
        rw [hΔφ_eq_zEval, hΔs_eq_zEval]
        have hp1 := zEvalPoly_zPow D.Uφ hD_vanish_Uφ a θ (φ := φ) hs6 hc6
        have hp2 := zEvalPoly_zPow D.Us hD_vanish_Us (m - a) θ (φ := φ) hs6 hc6
        rw [← hp1.1, ← hp2.1]
        have h6m : a * 6 + (m - a) * 6 = 6 * m := by omega
        rw [← h6m]
        -- Direct zEvalPoly_zMul using hp1.2 and hp2.2!
        unfold zEvalPoly zMul
        have hterm' : ∀ q ∈ Finset.range (a * 6 + (m - a) * 6 + 1),
            (wpolySumRange (q + 1) fun k =>
              if hk : k ≤ q then wpolyCast (by omega : k + (q - k) = q) ((zPow D.Uφ a k).mul (zPow D.Us (m - a) (q - k)))
              else WPoly.zero s₀ c₀ (radQ R₀ 6) q).eval (θ : ℂ) φ s c =
            ∑ k ∈ Finset.range (q + 1), (zPow D.Uφ a k).eval (θ : ℂ) φ s c * (zPow D.Us (m - a) (q - k)).eval (θ : ℂ) φ s c := by
          intro q _
          rw [eval_wpolySumRange (q + 1) _ θ hs6 hc6]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [hk', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs6 hc6]
        rw [Finset.sum_congr rfl hterm', Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        have h1 : (∑ q ∈ Finset.range (a * 6 + (m - a) * 6 + 1), ∑ k ∈ Finset.range (q + 1),
            (zPow D.Uφ a k).eval (θ : ℂ) φ s c * (zPow D.Us (m - a) (q - k)).eval (θ : ℂ) φ s c) =
            ∑ p ∈ (Finset.range (a * 6 + (m - a) * 6 + 1) ×ˢ Finset.range (a * 6 + (m - a) * 6 + 1)).filter
              (fun p => p.1 + p.2 ≤ a * 6 + (m - a) * 6),
              (zPow D.Uφ a p.1).eval (θ : ℂ) φ s c * (zPow D.Us (m - a) p.2).eval (θ : ℂ) φ s c := by
          rw [← Finset.sum_sigma (f := fun x : Σ _ : ℕ, ℕ => (zPow D.Uφ a x.2).eval (θ : ℂ) φ s c * (zPow D.Us (m - a) (x.1 - x.2)).eval (θ : ℂ) φ s c)]
          refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
          · intro x₁ hx₁ x₂ hx₂ heq
            rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hx₁ hx₂
            have h1' : x₁.2 = x₂.2 := congrArg Prod.fst heq
            have h2' : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (heq_of_eq h1')
          · intro p hp
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
            refine ⟨⟨p.1 + p.2, p.1⟩, by rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]; dsimp only; omega, by ext <;> simp⟩
          · intro _ _; rfl
        rw [h1, ← Finset.sum_product']
        refine Finset.sum_subset (fun p hp => ?_) (fun p _ hp_not => ?_)
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
        · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp_not
          by_cases h1' : a * 6 < p.1
          · rw [hp1.2 p.1 h1', zero_mul]
          · have h2' : (m - a) * 6 < p.2 := by omega
            rw [hp2.2 p.2 h2', mul_zero]
      -- Split range (6 * m + 1) into range 6 and Icc 6 (6 * m) (noting when m = 0, range 6 has only k = 0 nonzero)!
      have hsplit_k : ∑ k ∈ Finset.range (6 * m + 1), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c =
          (∑ k ∈ Finset.range 6, (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) +
          (∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) := by
        cases m with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          simp only [mul_zero, Nat.sub_self, show Finset.Icc 6 0 = ∅ by decide, Finset.sum_empty, add_zero]
          have h1 : Finset.range 6 = insert 0 (Finset.Icc 1 5) := by decide
          rw [h1, Finset.sum_insert (by decide), Finset.range_one, Finset.sum_singleton]
          have hrest : ∑ k ∈ Finset.Icc 1 5, (zMul (zPow D.Uφ 0) (zPow D.Us 0) k).eval (θ : ℂ) φ s c = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            unfold zMul; rw [eval_wpolySumRange (k + 1) _ θ hs6 hc6]
            refine Finset.sum_eq_zero fun i hi => ?_
            have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            simp only [hi', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs6 hc6]
            by_cases hi0 : i = 0
            · subst hi0
              obtain ⟨t, ht⟩ : ∃ t, k - 0 = t + 1 := ⟨k - 1, by omega⟩
              rw [ht]; simp [zPow, zOne, WPoly.eval_zero]
            · obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
              simp [zPow, zOne, WPoly.eval_zero]
          rw [hrest, add_zero]
        | succ m' =>
          have hdisj : Disjoint (Finset.range 6) (Finset.Icc 6 (6 * (m' + 1))) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => by
              rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
          have hunion : Finset.range (6 * (m' + 1) + 1) = Finset.range 6 ∪ Finset.Icc 6 (6 * (m' + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          rw [hunion, Finset.sum_union hdisj]
      have hiter_eq : (iterDPhi a (iterDS (R₀ / 12) (by positivity) (m - a) (by
          have hle : ((m - a : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m a
          nlinarith) h)).eval (θ : ℂ) φ s c =
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c :=
        iterDS_eval_congr (R₀ / 12) (by positivity) (by omega : m - a = min (m - a) 5) _ _ a h _ _ _ _
      rw [hiter_eq]
      calc (m.choose a : ℂ) * (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c * Δφ ^ a * Δs ^ (m - a) / (m.factorial : ℂ)
          = ((m.choose a : ℂ) / (m.factorial : ℂ)) * (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
              (Δφ ^ a * Δs ^ (m - a)) := by ring
        _ = (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) * (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c * _ := by
              rw [hch, hpow_eq, hsplit_k]
    rw [Finset.sum_congr rfl hterm_m]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    -- Swap ∑_{m < 6} ∑_{k < 6} = ∑_{q ∈ Icc 1 6} ∑_{m < q} using vanishing when k < m!
    have hvanish_lt : ∀ m a k : ℕ, a ≤ m → k < m →
        (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c = 0 := by
      intro m a k ha hkm
      unfold zMul; rw [eval_wpolySumRange (k + 1) _ θ hs6 hc6]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [hi', ↓reduceDIte, eval_wpolyCast, WPoly.eval_mul _ _ θ hs6 hc6]
      by_cases hia : i < a
      · rw [zPow_eval_eq_zero_of_lt D.Uφ hD_zero_Uφ a i hia θ hs6 hc6, zero_mul]
      · have hki : k - i < m - a := by omega
        rw [zPow_eval_eq_zero_of_lt D.Us hD_zero_Us (m - a) (k - i) hki θ hs6 hc6, mul_zero]
    -- Reorder ∑_{m < 6} ∑_{a ≤ m} ∑_{k < 6} → ∑_{q ∈ Icc 1 6} ∑_{m < q} ∑_{a ≤ m}!
    have hswap : (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.range 6, (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) =
        ∑ k ∈ Finset.range 6, ∑ m ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (m + 1),
          (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
            (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
            (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c := by
      simp_rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1), ∑ k ∈ Finset.range 6, _
          = ∑ m ∈ Finset.range 6, ∑ k ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1), _ :=
            Finset.sum_congr rfl fun m _ => Finset.sum_comm
        _ = ∑ k ∈ Finset.range 6, ∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1), _ :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range 6, ∑ m ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (m + 1), _ := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hk6 : k < 6 := Finset.mem_range.mp hk
            symm
            refine Finset.sum_subset (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega)) ?_
            intro m _ hm_not
            have hkm : k < m := by rw [Finset.mem_range] at hm_not; omega
            refine Finset.sum_eq_zero fun a ha => ?_
            have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [hvanish_lt m a k ha_le hkm, mul_zero]
    rw [hswap]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun _ _ _ _ h => Nat.succ.inj h)
      (fun q hq => ⟨q - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun k _ => by simp)
  -- Expand gv Taylor polynomial (b < 5) into k < 5 (canceled!) + k ≥ 5 (Tail_v)!
  have hgv_poly : ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ) =
      (∑ q ∈ Finset.Icc 1 6, if 2 ≤ q then ∑ b ∈ Finset.range (q - 1),
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          (zPow D.Us b (q - 2)).eval (θ : ℂ) φ s c
       else 0) +
      (∑ b ∈ Finset.range 5,
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c) := by
    have hterm_b : ∀ b ∈ Finset.range 5,
        iteratedDeriv b gv 0 / (b.factorial : ℂ) =
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          (∑ k ∈ Finset.range 5, (zPow D.Us b k).eval (θ : ℂ) φ s c +
           ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c) := by
      intro b hb
      have hb4 : b ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hbk : (b : ℝ) * (R₀ / 12) < R₀ := by
        have hb_r : (b : ℝ) ≤ 4 := by exact_mod_cast hb4
        nlinarith
      have hsub_b : radQ R₀ 7 ≤ R₀ - (b : ℝ) * (R₀ / 12) := by
        have : (b : ℝ) ≤ 7 := by exact_mod_cast (show b ≤ 7 by omega)
        unfold radQ; nlinarith
      have hderiv := iteratedDeriv_eval_line (R₀ / 12) (by positivity) b hbk v₂ θ φ s c Δφ Δs hRt_pos
        (ball_subset_ball hsub_b hc7) (fun z hz => ball_subset_ball hsub_b (hs_line7 z hz)) 0 h0_mem
      rw [hderiv]
      -- Since v₂ has J = 0, iterDPhi a (iterDS ... v₂) = 0 for all a ≥ 1!
      have ha0_only : ∑ a ∈ Finset.range (b + 1), (b.choose a : ℂ) *
          (iterDPhi a (iterDS (R₀ / 12) (by positivity) (b - a) (by
            have : ((b - a : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b a
            nlinarith) v₂)).eval (θ : ℂ) (φ + 0 * Δφ) (s + 0 * Δs) c * Δφ ^ a * Δs ^ (b - a) =
          (iterDS (R₀ / 12) (by positivity) b hbk v₂).eval (θ : ℂ) φ s c * Δs ^ b := by
        rw [Finset.sum_eq_single 0]
        · simp [iterDPhi]
        · intro a _ ha0
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
          have h0_eval : (iterDPhi (a' + 1) (iterDS (R₀ / 12) (by positivity) (b - (a' + 1)) (by
              have : ((b - (a' + 1) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sub_le b (a' + 1)
              nlinarith) v₂)).eval (θ : ℂ) (φ + 0 * Δφ) (s + 0 * Δs) c = 0 := by
            unfold WPoly.eval
            simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
            simp [iterDPhi_coeff]
          rw [h0_eval]; ring
        · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.succ_pos b))).elim
      rw [ha0_only]
      have hpow_eq : Δs ^ b = ∑ k ∈ Finset.range (6 * b + 1), (zPow D.Us b k).eval (θ : ℂ) φ s c := by
        rw [hΔs_eq_zEval]
        have hp := (zEvalPoly_zPow D.Us hD_vanish_Us b θ (φ := φ) hs6 hc6).1
        rw [← hp, mul_comm b 6]; rfl
      have hsplit_k : ∑ k ∈ Finset.range (6 * b + 1), (zPow D.Us b k).eval (θ : ℂ) φ s c =
          (∑ k ∈ Finset.range 5, (zPow D.Us b k).eval (θ : ℂ) φ s c) +
          (∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c) := by
        cases b with
        | zero =>
          simp only [mul_zero, show Finset.Icc 5 0 = ∅ by decide, Finset.sum_empty, add_zero]
          have h1 : Finset.range 5 = insert 0 (Finset.Icc 1 4) := by decide
          rw [h1, Finset.sum_insert (by decide), Finset.range_one, Finset.sum_singleton]
          have hrest : ∑ k ∈ Finset.Icc 1 4, (zPow D.Us 0 k).eval (θ : ℂ) φ s c = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)
            simp [zPow, zOne, WPoly.eval_zero]
          rw [hrest, add_zero]
        | succ b' =>
          have hdisj : Disjoint (Finset.range 5) (Finset.Icc 5 (6 * (b' + 1))) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 => by
              rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
          have hunion : Finset.range (6 * (b' + 1) + 1) = Finset.range 5 ∪ Finset.Icc 5 (6 * (b' + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          rw [hunion, Finset.sum_union hdisj]
      have hiter_eq : (iterDS (R₀ / 12) (by positivity) b hbk v₂).eval (θ : ℂ) φ s c =
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c :=
        iterDS_eval_congr (R₀ / 12) (by positivity) (by omega : b = min b 5) _ _ 0 v₂ _ _ _ _
      rw [hiter_eq, hpow_eq, hsplit_k]; ring
    rw [Finset.sum_congr rfl hterm_b]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    have hswap : (∑ b ∈ Finset.range 5,
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.range 5, (zPow D.Us b k).eval (θ : ℂ) φ s c) =
        ∑ k ∈ Finset.range 5, ∑ b ∈ Finset.range (k + 1),
          (1 / (b.factorial : ℂ)) *
            (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
            (zPow D.Us b k).eval (θ : ℂ) φ s c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk5 : k < 5 := Finset.mem_range.mp hk
      symm
      refine Finset.sum_subset (fun b hb => Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega)) ?_
      intro b _ hb_not
      have hkb : k < b := by rw [Finset.mem_range] at hb_not; omega
      rw [zPow_eval_eq_zero_of_lt D.Us hD_zero_Us b k hkb θ hs6 hc6, mul_zero]
    rw [hswap]
    have hIcc_split : Finset.Icc 1 6 = insert 1 (Finset.Icc 2 6) := by decide
    rw [hIcc_split, Finset.sum_insert (by decide)]
    simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, zero_add]
    refine Finset.sum_bij (fun k _ => k + 2)
      (fun k hk => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega))
      (fun _ _ _ _ h => by omega)
      (fun q hq => ⟨q - 2, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hq; omega),
        by have := Finset.mem_Icc.mp hq; omega⟩)
      (fun k _ => by
        simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Nat.add_sub_cancel])
  -- Sum the s-homological equation over q ∈ Icc 1 6 and assemble defS as the 5 O(η^7) terms!
  have hsum_hom :
      (∑ q ∈ Finset.Icc 1 6, (D.Us q).evalDTheta (θ : ℂ) φ s c) +
      (2 * (N : ℂ) + s) * (∑ q ∈ Finset.Icc 1 6, (D.Us q).dPhi.eval (θ : ℂ) φ s c) +
      (∑ q ∈ Finset.Icc 1 6, (D.As q).coeff 0 0 s c) =
      (∑ q ∈ Finset.Icc 1 6, ∑ m ∈ Finset.range q, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) (q - 1)).eval (θ : ℂ) φ s c) +
      (∑ q ∈ Finset.Icc 1 6, if 2 ≤ q then ∑ b ∈ Finset.range (q - 1),
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          (zPow D.Us b (q - 2)).eval (θ : ℂ) φ s c
       else 0) -
      ∑ q ∈ Finset.Icc 1 6, ∑ p ∈ Finset.Ico 1 q,
        ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ (q - p)).coeff 0 0 s c +
         (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As (q - p)).coeff 0 0 s c) := by
    have heq := Finset.sum_congr rfl fun q hq =>
      avgStage_homological_s N hs₀ hR₀ hR₀_le h v₂ (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2 θ φ hs7 hc7
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_add_distrib] at heq
    exact heq
  have hprod_s : (∑ p ∈ Finset.Icc 1 6, (D.Us p).dPhi.eval (θ : ℂ) φ s c) *
        (∑ r ∈ Finset.Icc 1 6, (D.Aφ r).coeff 0 0 s c) +
      (∑ p ∈ Finset.Icc 1 6, (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c) *
        (∑ r ∈ Finset.Icc 1 6, (D.As r).coeff 0 0 s c) =
      ∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
        ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
         (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c) := by
    rw [Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => (Finset.sum_add_distrib).symm
  have hdiag_s := sum_Icc6_sub_diag fun p r =>
    (D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
    (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c
  -- Exact decomposition of defS into the 5 O(η^7) terms!
  have hdefS_eq : defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c =
      (gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ)) +
      (gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ)) +
      (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) +
      (∑ b ∈ Finset.range 5,
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c) -
      (∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
        if 7 ≤ p + r then
          ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
           (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c)
        else 0) := by
    have h1 : defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c =
        gh 1 + gv 1 -
        (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          (2 * (N : ℂ) + s) * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          Bs N hs₀ hR₀ hR₀_le h v₂ s c) -
        (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * Bphi N hs₀ hR₀ hR₀_le h v₂ s c +
         dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * Bs N hs₀ hR₀ hR₀_le h v₂ s c) := by
      unfold defS; dsimp only [gh, gv, Δφ, Δs]; simp only [one_mul]; ring
    rw [h1]
    unfold dθDeltaS dφDeltaS dsDeltaS Bphi Bs
    dsimp only [D] at hgh_poly hgv_poly hsum_hom hprod_s hdiag_s ⊢
    linear_combination hgh_poly + hgv_poly - hsum_hom - hprod_s - hdiag_s
  rw [hdefS_eq]
  -- Bound the remaining 3 pieces (Tail_h, Tail_v, Cross) by K_tail_h * η^7, K_tail_v * η^7, K_cross * η^7!
  have htail_h_bd : ‖∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
      (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
        (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
        ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c‖ ≤
      K_tail_h * η ^ 7 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range 6, ‖∑ a ∈ Finset.range (m + 1),
          (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
            (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
            ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c‖
        ≤ ∑ _m ∈ Finset.range 6, (6 * (31 * (Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h) *
            (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 7)) := by
          refine Finset.sum_le_sum fun m hm => (norm_sum_le _ _).trans ?_
          have hm5 : m ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          calc ∑ a ∈ Finset.range (m + 1), ‖(1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
                (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
                ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c‖
              ≤ ∑ _a ∈ Finset.range (m + 1), (31 * (Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h) *
                  (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 7) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
                rw [norm_mul, norm_mul]
                have hfac : ‖(1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ))‖ ≤ 1 := by
                  rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (by positivity)]
                  exact_mod_cast Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos (m - a))
                have h_h : ‖(iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c‖ ≤
                    Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h * η := by
                  have hsub : radQ R₀ 7 ≤ R₀ - ((min (m - a) 5 : ℕ) : ℝ) * (R₀ / 12) := by
                    have hle : ((min (m - a) 5 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show min (m - a) 5 ≤ 7 by omega)
                    unfold radQ; nlinarith
                  have h1 := WPoly.norm_eval_le (iterDPhi a (iterDS5 hR₀ (m - a) h))
                    hδ θ hφ (ball_subset_ball hsub hs7) (ball_subset_ball hsub hc7)
                  have h2 := wnorm_iterDPhi_le a (iterDS5 hR₀ (m - a) h)
                  have hb5 : ((min (m - a) 5 : ℕ) : ℝ) * (R₀ / 12) < R₀ := by
                    have hle : ((min (m - a) 5 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.min_le_right (m - a) 5
                    nlinarith
                  have h3 := wnorm_iterDS_le (R₀ / 12) (by positivity) (min (m - a) 5) hb5 h
                  have h2a : (2 * ((1 : ℕ) : ℝ)) ^ a ≤ 2 ^ 5 := by
                    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show a ≤ 5 by omega)
                  have hinv : 1 / (R₀ / 12) ^ (min (m - a) 5) ≤ invS ^ 5 := by
                    rw [← one_div_pow]
                    exact (pow_le_pow_left₀ (by positivity) hinvS_ge (min (m - a) 5)).trans
                      (pow_le_pow_right₀ hinvS1 (Nat.min_le_right (m - a) 5))
                  calc _ ≤ Real.exp (2 * ((1 : ℕ) : ℝ) * δ_φ) * ((2 * ((1 : ℕ) : ℝ)) ^ a * (h.wnorm / (R₀ / 12) ^ (min (m - a) 5))) :=
                        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity))
                    _ = Real.exp (2 * δ_φ) * ((2 * ((1 : ℕ) : ℝ)) ^ a * (1 / (R₀ / 12) ^ (min (m - a) 5))) * h.wnorm := by simp; ring
                    _ ≤ Real.exp (2 * δ_φ) * (2 ^ 5 * invS ^ 5) * (C_h * η) := by
                        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h2a hinv (by positivity) (by positivity)) (by positivity))
                          hh_bd (WPoly.wnorm_nonneg _) (by positivity)
                    _ = Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h * η := by ring
                have h_sum_k : ‖∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c‖ ≤
                    31 * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 6 := by
                  refine (norm_sum_le _ _).trans ?_
                  calc ∑ k ∈ Finset.Icc 6 (6 * m), ‖(zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c‖
                      ≤ ∑ _k ∈ Finset.Icc 6 (6 * m), (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5 * η ^ 6) := by
                        refine Finset.sum_le_sum fun k hk => ?_
                        have hk6 : 6 ≤ k := (Finset.mem_Icc.mp hk).1
                        have hk30 : k ≤ 30 := (Finset.mem_Icc.mp hk).2.trans (by omega)
                        have h1 := WPoly.norm_eval_le (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k) hδ θ hφ hs6 hc6
                        have hEk : Real.exp (2 * (k : ℝ) * δ_φ) ≤ Real.exp (60 * δ_φ) :=
                          Real.exp_le_exp.mpr (by
                            have hk_r : (k : ℝ) ≤ 30 := by exact_mod_cast hk30
                            nlinarith)
                        have hwn : (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).wnorm ≤ 31 ^ 6 * C6 ^ 5 * η ^ 6 := by
                          unfold zMul
                          refine (wnorm_wpolySumRange_le (k + 1) _).trans ?_
                          calc ∑ i ∈ Finset.range (k + 1), _
                              ≤ ∑ _i ∈ Finset.range (k + 1), (31 ^ 5 * C6 ^ 5 * η ^ k) := by
                                refine Finset.sum_le_sum fun i hi => ?_
                                have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                                simp only [hi', ↓reduceDIte, wnorm_wpolyCast]
                                refine (WPoly.wnorm_mul_le _ _).trans ?_
                                have hp1 := wnorm_zPow_le D.Uφ hη0.le (by linarith) (fun j => (hC6 j).1) a i
                                have hp2 := wnorm_zPow_le D.Us hη0.le (by linarith) (fun j => (hC6 j).2.1) (m - a) (k - i)
                                have hi31 : ((i + 1 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (show i + 1 ≤ 31 by omega)
                                have hki31 : ((k - i + 1 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (show k - i + 1 ≤ 31 by omega)
                                have h31_a : ((i + 1 : ℕ) : ℝ) ^ a * ((k - i + 1 : ℕ) : ℝ) ^ (m - a) ≤ 31 ^ 5 := by
                                  calc _ ≤ 31 ^ a * 31 ^ (m - a) :=
                                        mul_le_mul (pow_le_pow_left₀ (by positivity) hi31 a)
                                          (pow_le_pow_left₀ (by positivity) hki31 (m - a)) (by positivity) (by positivity)
                                    _ = 31 ^ m := by rw [← pow_add, Nat.add_sub_of_le ha_le]
                                    _ ≤ 31 ^ 5 := pow_le_pow_right₀ (by norm_num) hm5
                                have hC_a : C6 ^ a * C6 ^ (m - a) ≤ C6 ^ 5 := by
                                  rw [← pow_add, Nat.add_sub_of_le ha_le]; exact pow_le_pow_right₀ hC6_1 hm5
                                calc _ ≤ (((i + 1 : ℕ) : ℝ) ^ a * C6 ^ a * η ^ i) *
                                      (((k - i + 1 : ℕ) : ℝ) ^ (m - a) * C6 ^ (m - a) * η ^ (k - i)) :=
                                      mul_le_mul hp1 hp2 (WPoly.wnorm_nonneg _) (by positivity)
                                  _ = (((i + 1 : ℕ) : ℝ) ^ a * ((k - i + 1 : ℕ) : ℝ) ^ (m - a)) *
                                      (C6 ^ a * C6 ^ (m - a)) * (η ^ i * η ^ (k - i)) := by ring
                                  _ ≤ 31 ^ 5 * C6 ^ 5 * (η ^ i * η ^ (k - i)) :=
                                      mul_le_mul_of_nonneg_right (mul_le_mul h31_a hC_a (by positivity) (by positivity)) (by positivity)
                                  _ = 31 ^ 5 * C6 ^ 5 * η ^ k := by rw [← pow_add, Nat.add_sub_of_le hi']
                            _ = ((k + 1 : ℕ) : ℝ) * (31 ^ 5 * C6 ^ 5 * η ^ k) := by
                                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                            _ ≤ 31 * (31 ^ 5 * C6 ^ 5 * η ^ 6) := by
                                have hk31 : ((k + 1 : ℕ) : ℝ) ≤ 31 := by exact_mod_cast (show k + 1 ≤ 31 by omega)
                                have hηk : η ^ k ≤ η ^ 6 := pow_le_pow_of_le_one hη0.le hη1 hk6
                                exact mul_le_mul hk31 (mul_le_mul_of_nonneg_left hηk (by positivity)) (by positivity) (by positivity)
                            _ = 31 ^ 6 * C6 ^ 5 * η ^ 6 := by ring
                        calc _ ≤ Real.exp (60 * δ_φ) * (31 ^ 6 * C6 ^ 5 * η ^ 6) :=
                              h1.trans (mul_le_mul hEk hwn (WPoly.wnorm_nonneg _) (by positivity))
                          _ = Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5 * η ^ 6 := by ring
                    _ = ((Finset.Icc 6 (6 * m)).card : ℝ) * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5 * η ^ 6) := by
                        rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ 31 * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 6 := by
                        have hcard : ((Finset.Icc 6 (6 * m)).card : ℝ) ≤ 31 := by
                          rw [Nat.card_Icc]; exact_mod_cast (show 6 * m + 1 - 6 ≤ 31 by omega)
                        calc _ ≤ 31 * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5 * η ^ 6) :=
                              mul_le_mul_of_nonneg_right hcard (by positivity)
                          _ = _ := by ring
                calc _ ≤ 1 * (Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h * η) *
                      (31 * (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 6) :=
                      mul_le_mul (mul_le_mul hfac h_h (norm_nonneg _) zero_le_one) h_sum_k (norm_nonneg _) (by positivity)
                  _ = 31 * (Real.exp (2 * δ_φ) * 2 ^ 5 * invS ^ 5 * C_h) *
                      (Real.exp (60 * δ_φ) * 31 ^ 6 * C6 ^ 5) * η ^ 7 := by ring
            _ = ((m + 1 : ℕ) : ℝ) * _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ ≤ 6 * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show m + 1 ≤ 6 by omega)) (by positivity)
      _ = K_tail_h * η ^ 7 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [K_tail_h]; ring
  have htail_v_bd : ‖∑ b ∈ Finset.range 5,
      (1 / (b.factorial : ℂ)) *
        (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
        ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c‖ ≤
      K_tail_v * η ^ 7 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ b ∈ Finset.range 5, ‖(1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c‖
        ≤ ∑ _b ∈ Finset.range 5, (25 * (invS ^ 4 * C_v) * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4) * η ^ 7) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb4 : b ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          rw [norm_mul, norm_mul]
          have hfac : ‖(1 / (b.factorial : ℂ))‖ ≤ 1 := by
            rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (by positivity)]
            exact_mod_cast Nat.factorial_pos b
          have h_v : ‖(iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c‖ ≤
              invS ^ 4 * C_v * η ^ 2 := by
            have hsub : radQ R₀ 7 ≤ R₀ - ((min b 5 : ℕ) : ℝ) * (R₀ / 12) := by
              have hle : ((min b 5 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (show min b 5 ≤ 7 by omega)
              unfold radQ; nlinarith
            have h1 := WPoly.norm_eval_le (iterDS5 hR₀ b v₂)
              hδ θ hφ (ball_subset_ball hsub hs7) (ball_subset_ball hsub hc7)
            have hb5 : ((min b 5 : ℕ) : ℝ) * (R₀ / 12) < R₀ := by
              have hle : ((min b 5 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.min_le_right b 5
              nlinarith
            have h2 := wnorm_iterDS_le (R₀ / 12) (by positivity) (min b 5) hb5 v₂
            have hinv : 1 / (R₀ / 12) ^ (min b 5) ≤ invS ^ 4 := by
              rw [← one_div_pow]
              exact (pow_le_pow_left₀ (by positivity) hinvS_ge (min b 5)).trans
                (pow_le_pow_right₀ hinvS1 (by omega))
            simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
            calc _ ≤ (1 / (R₀ / 12) ^ (min b 5)) * v₂.wnorm := by
                  simpa [div_eq_mul_inv, mul_comm] using h1.trans h2
              _ ≤ invS ^ 4 * (C_v * η ^ 2) := mul_le_mul hinv hv_bd (WPoly.wnorm_nonneg _) (by positivity)
              _ = invS ^ 4 * C_v * η ^ 2 := by ring
          have h_sum_k : ‖∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c‖ ≤
              25 * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4) * η ^ 5 := by
            refine (norm_sum_le _ _).trans ?_
            calc ∑ k ∈ Finset.Icc 5 (6 * b), ‖(zPow D.Us b k).eval (θ : ℂ) φ s c‖
                ≤ ∑ _k ∈ Finset.Icc 5 (6 * b), (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4 * η ^ 5) := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
                  have hk24 : k ≤ 24 := (Finset.mem_Icc.mp hk).2.trans (by omega)
                  have h1 := WPoly.norm_eval_le (zPow D.Us b k) hδ θ hφ hs6 hc6
                  have hEk : Real.exp (2 * (k : ℝ) * δ_φ) ≤ Real.exp (48 * δ_φ) :=
                    Real.exp_le_exp.mpr (by
                      have hk_r : (k : ℝ) ≤ 24 := by exact_mod_cast hk24
                      nlinarith)
                  have hwn : (zPow D.Us b k).wnorm ≤ 25 ^ 4 * C6 ^ 4 * η ^ 5 := by
                    have hp := wnorm_zPow_le D.Us hη0.le (by linarith) (fun j => (hC6 j).2.1) b k
                    have hk25 : ((k + 1 : ℕ) : ℝ) ^ b ≤ 25 ^ 4 :=
                      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show k + 1 ≤ 25 by omega)) b).trans
                        (pow_le_pow_right₀ (by norm_num) hb4)
                    have hC4 : C6 ^ b ≤ C6 ^ 4 := pow_le_pow_right₀ hC6_1 hb4
                    have hη5 : η ^ k ≤ η ^ 5 := pow_le_pow_of_le_one hη0.le hη1 hk5
                    exact hp.trans (mul_le_mul (mul_le_mul hk25 hC4 (by positivity) (by positivity)) hη5
                      (by positivity) (by positivity))
                  calc _ ≤ Real.exp (48 * δ_φ) * (25 ^ 4 * C6 ^ 4 * η ^ 5) :=
                        h1.trans (mul_le_mul hEk hwn (WPoly.wnorm_nonneg _) (by positivity))
                    _ = Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4 * η ^ 5 := by ring
              _ = ((Finset.Icc 5 (6 * b)).card : ℝ) * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4 * η ^ 5) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 25 * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4) * η ^ 5 := by
                  have hcard : ((Finset.Icc 5 (6 * b)).card : ℝ) ≤ 25 := by
                    rw [Nat.card_Icc]; exact_mod_cast (show 6 * b + 1 - 5 ≤ 25 by omega)
                  calc _ ≤ 25 * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4 * η ^ 5) :=
                        mul_le_mul_of_nonneg_right hcard (by positivity)
                    _ = _ := by ring
          calc _ ≤ 1 * (invS ^ 4 * C_v * η ^ 2) * (25 * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4) * η ^ 5) :=
                mul_le_mul (mul_le_mul hfac h_v (norm_nonneg _) zero_le_one) h_sum_k (norm_nonneg _) (by positivity)
            _ = 25 * (invS ^ 4 * C_v) * (Real.exp (48 * δ_φ) * 25 ^ 4 * C6 ^ 4) * η ^ 7 := by ring
      _ = K_tail_v * η ^ 7 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [K_tail_v]; ring
  have hcross_bd : ‖∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
      if 7 ≤ p + r then
        ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
         (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c)
      else 0‖ ≤ K_cross * η ^ 7 := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p ∈ Finset.Icc 1 6, ‖∑ r ∈ Finset.Icc 1 6, _‖
        ≤ ∑ _p ∈ Finset.Icc 1 6, (6 * (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7)) := by
          refine Finset.sum_le_sum fun p hp => (norm_sum_le _ _).trans ?_
          have hp6 : p ≤ 6 := (Finset.mem_Icc.mp hp).2
          calc ∑ r ∈ Finset.Icc 1 6, ‖_‖
              ≤ ∑ _r ∈ Finset.Icc 1 6, (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7) := by
                refine Finset.sum_le_sum fun r hr => ?_
                split_ifs with hpr
                · refine (norm_add_le _ _).trans ?_
                  have hE_p : Real.exp (2 * (p : ℝ) * δ_φ) ≤ E :=
                    Real.exp_le_exp.mpr (by
                      have hp_r : (p : ℝ) ≤ 6 := by exact_mod_cast hp6
                      nlinarith)
                  have hdφ : ‖(D.Us p).dPhi.eval (θ : ℂ) φ s c‖ ≤ E * (12 * C6 * η ^ p) := by
                    have h1 := WPoly.norm_eval_le (D.Us p).dPhi hδ θ hφ hs6 hc6
                    have h2 := (D.Us p).wnorm_dPhi_le
                    have h3 := (hC6 p).2.1
                    have hp12 : 2 * (p : ℝ) ≤ 12 := by
                      have hp_r : (p : ℝ) ≤ 6 := by exact_mod_cast hp6
                      linarith
                    calc _ ≤ Real.exp (2 * (p : ℝ) * δ_φ) * (2 * (p : ℝ) * (C6 * η ^ p)) :=
                          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))) (by positivity))
                      _ ≤ E * (12 * (C6 * η ^ p)) := by gcongr
                      _ = E * (12 * C6 * η ^ p) := by ring
                  have hds : ‖(dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c‖ ≤ E * ((1 / step) * C6 * η ^ p) := by
                    have h1 := WPoly.norm_eval_le (dS67 hR₀ (D.Us p)) hδ θ hφ hs7 hc7
                    have h2 := (D.Us p).wnorm_dS_le (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
                    rw [radQ_sub_succ R₀ 6] at h2
                    have h3 := (hC6 p).2.1
                    calc _ ≤ Real.exp (2 * (p : ℝ) * δ_φ) * (C6 * η ^ p / step) :=
                          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (div_le_div_of_nonneg_right h3 hstep.le)) (by positivity))
                      _ ≤ E * ((1 / step) * C6 * η ^ p) := by
                          rw [div_eq_mul_inv, show (1 / step) * C6 * η ^ p = C6 * η ^ p * step⁻¹ by ring]
                          exact mul_le_mul_of_nonneg_right hE_p (by positivity)
                  have hAφ_bd : ‖(D.Aφ r).coeff 0 0 s c‖ ≤ C6 * η ^ r := by
                    have h1 := WPoly.norm_eval_le (D.Aφ r) hδ θ hφ hs6 hc6
                    rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) r _ _ _ _).1] at h1
                    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
                    exact h1.trans (hC6 r).2.2.1
                  have hAs_bd : ‖(D.As r).coeff 0 0 s c‖ ≤ C6 * η ^ r := by
                    have h1 := WPoly.norm_eval_le (D.As r) hδ θ hφ hs6 hc6
                    rw [(avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) r _ _ _ _).2] at h1
                    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.exp_zero, one_mul] at h1
                    exact h1.trans (hC6 r).2.2.2
                  have hη_pow : η ^ p * η ^ r ≤ η ^ 7 := by
                    rw [← pow_add]; exact pow_le_pow_of_le_one hη0.le hη1 hpr
                  rw [norm_mul, norm_mul]
                  calc _ ≤ (E * (12 * C6 * η ^ p)) * (C6 * η ^ r) + (E * ((1 / step) * C6 * η ^ p)) * (C6 * η ^ r) :=
                        add_le_add (mul_le_mul hdφ hAφ_bd (norm_nonneg _) (by positivity))
                          (mul_le_mul hds hAs_bd (norm_nonneg _) (by positivity))
                    _ = E * (12 + 1 / step) * C6 ^ 2 * (η ^ p * η ^ r) := by ring
                    _ ≤ E * (12 + 1 / step) * C6 ^ 2 * η ^ 7 :=
                        mul_le_mul_of_nonneg_left hη_pow (by positivity)
                · rw [norm_zero]; positivity
            _ = 6 * (E * (12 + 1 / step) * C6 ^ 2 * η ^ 7) := by
                rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; ring
      _ = K_cross * η ^ 7 := by
          rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [K_cross]; ring
  -- Combine all 5 bounds via triangle inequality!
  have htri1 := norm_sub_le
    ((gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ)) +
      (gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ)) +
      (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c) +
      (∑ b ∈ Finset.range 5,
        (1 / (b.factorial : ℂ)) *
          (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c))
    (∑ p ∈ Finset.Icc 1 6, ∑ r ∈ Finset.Icc 1 6,
      if 7 ≤ p + r then
        ((D.Us p).dPhi.eval (θ : ℂ) φ s c * (D.Aφ r).coeff 0 0 s c +
         (dS67 hR₀ (D.Us p)).eval (θ : ℂ) φ s c * (D.As r).coeff 0 0 s c)
      else 0)
  have htri2 := norm_add_le
    ((gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ)) +
      (gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ)) +
      (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
          (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
          ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c))
    (∑ b ∈ Finset.range 5,
      (1 / (b.factorial : ℂ)) *
        (iterDS5 hR₀ b v₂).eval (θ : ℂ) φ s c *
        ∑ k ∈ Finset.Icc 5 (6 * b), (zPow D.Us b k).eval (θ : ℂ) φ s c)
  have htri3 := norm_add_le
    ((gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ)) +
      (gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ)))
    (∑ m ∈ Finset.range 6, ∑ a ∈ Finset.range (m + 1),
      (1 / ((a.factorial * (m - a).factorial : ℕ) : ℂ)) *
        (iterDPhi a (iterDS5 hR₀ (m - a) h)).eval (θ : ℂ) φ s c *
        ∑ k ∈ Finset.Icc 6 (6 * m), (zMul (zPow D.Uφ a) (zPow D.Us (m - a)) k).eval (θ : ℂ) φ s c)
  have htri4 := norm_add_le
    (gh 1 - ∑ m ∈ Finset.range 6, iteratedDeriv m gh 0 / (m.factorial : ℂ))
    (gv 1 - ∑ b ∈ Finset.range 5, iteratedDeriv b gv 0 / (b.factorial : ℂ))
  have hsum_K : (K_rem_h + K_rem_v + K_tail_h + K_tail_v + K_cross) * η ^ 7 =
      K_rem_h * η ^ 7 + K_rem_v * η ^ 7 + K_tail_h * η ^ 7 + K_tail_v * η ^ 7 + K_cross * η ^ 7 := by ring
  linarith

end UniformDefectBounds

section Cramer

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-! ### 3. 2×2 Cramer Inversion of `D_y W = I + O(η)` & Exact ODE Pullback Identity -/

/-- Determinant `det(D_y W) = (1 + ∂_φ Δφ)(1 + ∂_s Δs) - (∂_s Δφ)(∂_φ Δs)`. -/
noncomputable def detDW (θ φ s c : ℂ) : ℂ :=
  (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) -
    dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c

/-- Pulled-back remainder `Rφ` (for an optional extra angular term `δφ : ℂ → ℂ`, zero for System 1
and `r^{119}/b^2` for System 2) via 2×2 Cramer's rule `(D_y W)⁻¹ · (defPhi + δφ(s + Δs), defS)`. -/
noncomputable def remPhi (δφ : ℂ → ℂ) (θ φ s c : ℂ) : ℂ :=
  ((1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) *
      (defPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c)) -
    dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c * defS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) /
  detDW N hs₀ hR₀ hR₀_le h v₂ θ φ s c

noncomputable def remS (δφ : ℂ → ℂ) (θ φ s c : ℂ) : ℂ :=
  (-dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c *
      (defPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c)) +
    (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * defS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) /
  detDW N hs₀ hR₀ hR₀_le h v₂ θ φ s c

/-- **Exact Algebraic ODE Pullback Identity**: whenever `detDW ≠ 0`,
`W_θ + (D_y W) · (A + R) = (2N + s + Δs + δφ(s + Δs), h(θ, W) + v₂(W))` IDENTICALLY! -/
lemma pullback_ode_identity (δφ : ℂ → ℂ) (θ φ s c : ℂ)
    (hdet : detDW N hs₀ hR₀ hR₀_le h v₂ θ φ s c ≠ 0) :
    (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c +
      (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) *
        (2 * (N : ℂ) + s + Bphi N hs₀ hR₀ hR₀_le h v₂ s c + remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c) +
      dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c *
        (Bs N hs₀ hR₀ hR₀_le h v₂ s c + remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c) =
      2 * (N : ℂ) + s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c +
        δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c)) ∧
    (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c +
      dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c *
        (2 * (N : ℂ) + s + Bphi N hs₀ hR₀ hR₀_le h v₂ s c + remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c) +
      (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) *
        (Bs N hs₀ hR₀ hR₀_le h v₂ s c + remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c) =
      h.eval θ (φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c +
        v₂.eval θ (φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c) := by
  have hcramer : ∀ (a b c' d x y : ℂ), a * d - b * c' ≠ 0 →
      a * ((d * x - b * y) / (a * d - b * c')) + b * ((-c' * x + a * y) / (a * d - b * c')) = x ∧
      c' * ((d * x - b * y) / (a * d - b * c')) + d * ((-c' * x + a * y) / (a * d - b * c')) = y := by
    intro a b c' d x y hne
    constructor
    · calc a * ((d * x - b * y) / (a * d - b * c')) + b * ((-c' * x + a * y) / (a * d - b * c'))
          = ((a * d - b * c') * x) / (a * d - b * c') := by ring
        _ = x := mul_div_cancel_left₀ x hne
    · calc c' * ((d * x - b * y) / (a * d - b * c')) + d * ((-c' * x + a * y) / (a * d - b * c'))
          = ((a * d - b * c') * y) / (a * d - b * c') := by ring
        _ = y := mul_div_cancel_left₀ y hne
  have h12 := hcramer
    (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c)
    (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c)
    (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c)
    (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c)
    (defPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c))
    (defS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) hdet
  have h1 : (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c +
      dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c * remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c =
      defPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) := h12.1
  have h2 : dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c * remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c +
      (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) * remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c =
      defS N hs₀ hR₀ hR₀_le h v₂ θ φ s c := h12.2
  constructor
  · have hdef := h1
    unfold defPhi at hdef
    linear_combination hdef
  · have hdef := h2
    unfold defS at hdef
    linear_combination hdef

end Cramer

section UniformRemBounds

variable {s₀ c₀ R₀ : ℝ}
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)

/-- **Main Uniform-in-`N` Order-6 Pulled-Back Remainder Bound**:
The constants `C_R ≥ 0`, `C_Δ > 0`, and `η₀ > 0` depend ONLY on `(R₀, C_h, C_v, C_δ, δ_φ)`
(completely independent of `N, h, v₂, η, δφ`!), and for every `N, h, v₂, 0 < η ≤ η₀, δφ`
meeting the `wnorm` / `δφ` hypotheses, on `ℝ × {|Im φ| ≤ δ_φ} × ball s₀ (radQ R₀ 8) × ball c₀ (radQ R₀ 8)`:
- `‖deltaPhi‖ ≤ C_Δ * η`, `‖deltaS‖ ≤ C_Δ * η`, `s + deltaS ∈ ball s₀ (radQ R₀ 7)`,
- `1 / 2 ≤ ‖detDW‖`, `‖remPhi‖ ≤ C_R * η ^ 7`, `‖remS‖ ≤ C_R * η ^ 7`! -/
theorem norm_remPhi_remS_le {C_h C_v C_δ δ_φ : ℝ}
    (hCh : 0 ≤ C_h) (hCv : 0 ≤ C_v) (hCδ : 0 ≤ C_δ) (hδ : 0 ≤ δ_φ) :
    ∃ (C_R C_Δ η₀ : ℝ), 0 ≤ C_R ∧ 0 < C_Δ ∧ 0 < η₀ ∧
      ∀ (N : ℕ) (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0) {η : ℝ}
        (δφ : ℂ → ℂ),
        0 < η → η ≤ η₀ → h.wnorm ≤ C_h * η → v₂.wnorm ≤ C_v * η ^ 2 →
        (∀ z ∈ ball (s₀ : ℂ) (radQ R₀ 7), ‖δφ z‖ ≤ C_δ * η ^ 7) →
        ∀ (θ : ℝ) {φ s c : ℂ}, |φ.im| ≤ δ_φ →
          s ∈ ball (s₀ : ℂ) (radQ R₀ 8) → c ∈ ball (c₀ : ℂ) (radQ R₀ 8) →
          ‖deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_Δ * η ∧
          ‖deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_Δ * η ∧
          s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c ∈ ball (s₀ : ℂ) (radQ R₀ 7) ∧
          (1 / 2 : ℝ) ≤ ‖detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ∧
          ‖remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c‖ ≤ C_R * η ^ 7 ∧
          ‖remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) φ s c‖ ≤ C_R * η ^ 7 := by
  obtain ⟨C6, hC6_1, hC6_all⟩ := avgStage_wnorm_bound hs₀ hR₀ hR₀_le hCh hCv 6 (by omega)
  obtain ⟨C_phi, hCphi_nn, hdefPhi_all⟩ := norm_defectPhi_le hs₀ hR₀ hR₀_le hCh hCv hδ
  obtain ⟨C_s, η_max, hCs_nn, hηmax_pos, hdefS_all⟩ := norm_defectS_le hs₀ hR₀ hR₀_le hCh hCv hδ
  let step : ℝ := R₀ / 12
  have hstep : 0 < step := by dsimp only [step]; positivity
  let E : ℝ := Real.exp (12 * δ_φ)
  let C_J : ℝ := 6 * E * max 12 (1 / step) * C6
  have hCJ_pos : 0 < C_J := by dsimp only [C_J]; positivity
  let C_Δ : ℝ := 6 * E * C6
  have hCΔ_pos : 0 < C_Δ := by dsimp only [C_Δ]; positivity
  let η₀ : ℝ := min (min 1 η_max) (min (1 / (8 * C_J)) (step / (2 * C_Δ)))
  have hη₀_pos : 0 < η₀ := lt_min (lt_min zero_lt_one hηmax_pos) (lt_min (by positivity) (by positivity))
  refine ⟨4 * (C_phi + C_δ + C_s), C_Δ, η₀, by positivity, hCΔ_pos, hη₀_pos,
    fun N h v₂ η δφ hη0 hη_le hh_bd hv_bd hδφ_bd θ φ s c hφ hs8 hc8 => ?_⟩
  have hη1 : η ≤ 1 := (hη_le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hη_max : η ≤ η_max := (hη_le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hC6 := hC6_all N h v₂ hη0.le hh_bd hv_bd
  have hdefPhi := hdefPhi_all N h v₂ hη0.le hη1 hh_bd hv_bd
  have hdefS := hdefS_all N h v₂ hη0 hη_max hh_bd hv_bd
  have hs7 : s ∈ ball (s₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs8
  have hc7 : c ∈ ball (c₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc8
  have hs6 : s ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs7
  have hc6 : c ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc7
  have hη_CJ : C_J * η ≤ 1 / 8 := by
    have h1 : η ≤ 1 / (8 * C_J) := (hη_le.trans (min_le_right _ _)).trans (min_le_left _ _)
    have := (le_div_iff₀ (by positivity : 0 < 8 * C_J)).mp h1
    linarith
  have hη_CΔ : C_Δ * η ≤ step / 2 := by
    have h1 : η ≤ step / (2 * C_Δ) := (hη_le.trans (min_le_right _ _)).trans (min_le_right _ _)
    have := (le_div_iff₀ (by positivity : 0 < 2 * C_Δ)).mp h1
    linarith
  -- Bound the 4 Jacobian entries by C_J * η ≤ 1/8!
  have hJ_bd : ‖dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 1 / 8 ∧
      ‖dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 1 / 8 ∧
      ‖dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 1 / 8 ∧
      ‖dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 1 / 8 := by
    have hdPhi_gen : ∀ (U : ZSeries s₀ c₀ (radQ R₀ 6)), (∀ q, (U q).wnorm ≤ C6 * η ^ q) →
        ‖∑ q ∈ Finset.Icc 1 6, (U q).dPhi.eval (θ : ℂ) φ s c‖ ≤ C_J * η := fun U hU => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 1 6, ‖(U q).dPhi.eval (θ : ℂ) φ s c‖
          ≤ ∑ _q ∈ Finset.Icc 1 6, (E * max 12 (1 / step) * C6 * η) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
            have h1 := WPoly.norm_eval_le (U q).dPhi hδ θ hφ hs6 hc6
            have h2 := (U q).wnorm_dPhi_le
            have hEq : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
              Real.exp_le_exp.mpr (by
                have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
                nlinarith)
            have hq12 : 2 * (q : ℝ) ≤ max 12 (1 / step) :=
              (show 2 * (q : ℝ) ≤ 12 by
                have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
                linarith).trans (le_max_left _ _)
            have hηq : η ^ q ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
            calc _ ≤ Real.exp (2 * (q : ℝ) * δ_φ) * (2 * (q : ℝ) * (C6 * η ^ q)) :=
                  h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hU q) (by positivity))) (by positivity))
              _ ≤ E * (max 12 (1 / step) * (C6 * η)) := by gcongr
              _ = E * max 12 (1 / step) * C6 * η := by ring
        _ = C_J * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_J]; ring
    have hdS_gen : ∀ (U : ZSeries s₀ c₀ (radQ R₀ 6)), (∀ q, (U q).wnorm ≤ C6 * η ^ q) →
        ‖∑ q ∈ Finset.Icc 1 6, (dS67 hR₀ (U q)).eval (θ : ℂ) φ s c‖ ≤ C_J * η := fun U hU => by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ q ∈ Finset.Icc 1 6, ‖(dS67 hR₀ (U q)).eval (θ : ℂ) φ s c‖
          ≤ ∑ _q ∈ Finset.Icc 1 6, (E * max 12 (1 / step) * C6 * η) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
            have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
            have h1 := WPoly.norm_eval_le (dS67 hR₀ (U q)) hδ θ hφ hs7 hc7
            have h2 := (U q).wnorm_dS_le (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
            rw [radQ_sub_succ R₀ 6] at h2
            have hEq : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
              Real.exp_le_exp.mpr (by
                have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
                nlinarith)
            have hinv : 1 / step ≤ max 12 (1 / step) := le_max_right _ _
            have hηq : η ^ q ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
            calc _ ≤ Real.exp (2 * (q : ℝ) * δ_φ) * ((1 / step) * (C6 * η ^ q)) := by
                  have h2' : (U q).wnorm / step ≤ (1 / step) * (C6 * η ^ q) := by
                    rw [div_eq_mul_inv, show (1 / step) * (C6 * η ^ q) = (C6 * η ^ q) * step⁻¹ by ring]
                    exact mul_le_mul_of_nonneg_right (hU q) (by positivity)
                  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h2') (by positivity))
              _ ≤ E * (max 12 (1 / step) * (C6 * η)) := by gcongr
              _ = E * max 12 (1 / step) * C6 * η := by ring
        _ = C_J * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_J]; ring
    exact ⟨(hdPhi_gen _ fun q => (hC6 q).1).trans hη_CJ,
           (hdS_gen _ fun q => (hC6 q).1).trans hη_CJ,
           (hdPhi_gen _ fun q => (hC6 q).2.1).trans hη_CJ,
           (hdS_gen _ fun q => (hC6 q).2.1).trans hη_CJ⟩
  obtain ⟨h11, h12, h21, h22⟩ := hJ_bd
  -- ‖detDW - 1‖ ≤ 1/8 + 1/8 + 1/64 + 1/64 = 9/32 < 1/2, so ‖detDW‖ ≥ 1/2!
  have hdet_lb : (1 / 2 : ℝ) ≤ ‖detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ := by
    have hdiff : detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c - 1 =
        dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
        dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
        dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c -
        dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c := by
      unfold detDW; ring
    have hdiff_le : ‖detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c - 1‖ ≤ 1 / 2 := by
      rw [hdiff]
      have htri1 := norm_sub_le
        (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
          dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
        (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
      have htri2 := norm_add_le
        (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
        (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
      have htri3 := norm_add_le
        (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
        (dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
      rw [norm_mul] at htri1 htri2
      nlinarith [norm_nonneg (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c),
                 norm_nonneg (dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c),
                 norm_nonneg (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c),
                 norm_nonneg (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)]
    have htri := norm_sub_norm_le (1 : ℂ) (detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
    rw [norm_sub_rev, norm_one] at htri
    linarith
  have hΔφ_le : ‖deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_Δ * η := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.Icc 1 6, ‖((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).eval (θ : ℂ) φ s c‖
        ≤ ∑ _q ∈ Finset.Icc 1 6, (E * C6 * η) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
          have h1 := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q) hδ θ hφ hs6 hc6
          have hEq : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
            Real.exp_le_exp.mpr (by
              have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
              nlinarith)
          have hηq : η ^ q ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
          calc _ ≤ E * (C6 * η ^ q) := h1.trans (mul_le_mul hEq (hC6 q).1 (WPoly.wnorm_nonneg _) (by positivity))
            _ ≤ E * (C6 * η) := by gcongr
            _ = E * C6 * η := by ring
      _ = C_Δ * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_Δ]; ring
  have hΔs_le : ‖deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_Δ * η := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Finset.Icc 1 6, ‖((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).eval (θ : ℂ) φ s c‖
        ≤ ∑ _q ∈ Finset.Icc 1 6, (E * C6 * η) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          have hq6 : q ≤ 6 := (Finset.mem_Icc.mp hq).2
          have h1 := WPoly.norm_eval_le ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q) hδ θ hφ hs6 hc6
          have hEq : Real.exp (2 * (q : ℝ) * δ_φ) ≤ E :=
            Real.exp_le_exp.mpr (by
              have hq_r : (q : ℝ) ≤ 6 := by exact_mod_cast hq6
              nlinarith)
          have hηq : η ^ q ≤ η := by simpa using pow_le_pow_of_le_one hη0.le hη1 hq1
          calc _ ≤ E * (C6 * η ^ q) := h1.trans (mul_le_mul hEq (hC6 q).2.1 (WPoly.wnorm_nonneg _) (by positivity))
            _ ≤ E * (C6 * η) := by gcongr
            _ = E * C6 * η := by ring
      _ = C_Δ * η := by rw [Finset.sum_const, show (Finset.Icc 1 6).card = 6 by decide, nsmul_eq_mul]; dsimp only [C_Δ]; ring
  -- s + Δs ∈ ball s₀ (radQ R₀ 7), so ‖δφ(s + Δs)‖ ≤ C_δ * η^7!
  have hsΔ_mem : s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c ∈ ball (s₀ : ℂ) (radQ R₀ 7) := by
    rw [mem_ball, dist_eq_norm] at hs8 ⊢
    have htri : ‖s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c - (s₀ : ℂ)‖ ≤
        ‖s - (s₀ : ℂ)‖ + ‖deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ := by
      simpa [add_sub_right_comm] using norm_add_le (s - (s₀ : ℂ)) (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)
    have hgap : radQ R₀ 8 + step = radQ R₀ 7 := by dsimp only [step]; unfold radQ; push_cast; ring
    linarith
  have hd1 : ‖defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c +
      δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)‖ ≤ (C_phi + C_δ) * η ^ 7 := by
    refine (norm_add_le _ _).trans ?_
    have := hdefPhi θ hφ hs7 hc7
    have := hδφ_bd _ hsΔ_mem
    linarith
  have hd2 : ‖defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ C_s * η ^ 7 :=
    hdefS θ hφ hs8 hc8
  have h1p22 : ‖1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  have h1p11 : ‖1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  refine ⟨hΔφ_le, hΔs_le, hsΔ_mem, hdet_lb, ?_, ?_⟩
  · unfold remPhi
    rw [norm_div]
    have hnum : ‖(1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) *
        (defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)) -
      dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c * defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤
        2 * (C_phi + C_δ + C_s) * η ^ 7 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have ha : ‖1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ *
          ‖defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)‖ ≤
          2 * ((C_phi + C_δ) * η ^ 7) := mul_le_mul h1p22 hd1 (norm_nonneg _) zero_le_two
      have hb : ‖dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ *
          ‖defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ (1 / 8) * (C_s * η ^ 7) :=
        mul_le_mul h12 hd2 (norm_nonneg _) (by norm_num)
      have hnn : 0 ≤ C_s * η ^ 7 := by positivity
      linarith
    calc _ ≤ (2 * (C_phi + C_δ + C_s) * η ^ 7) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hdet_lb
      _ = 4 * (C_phi + C_δ + C_s) * η ^ 7 := by ring
  · unfold remS
    rw [norm_div]
    have hnum : ‖-dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c *
        (defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)) +
      (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) * defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤
        2 * (C_phi + C_δ + C_s) * η ^ 7 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_neg, norm_mul]
      have ha : ‖dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ *
          ‖defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c + δφ (s + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)‖ ≤
          (1 / 8) * ((C_phi + C_δ) * η ^ 7) := mul_le_mul h21 hd1 (norm_nonneg _) (by norm_num)
      have hb : ‖1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ *
          ‖defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c‖ ≤ 2 * (C_s * η ^ 7) :=
        mul_le_mul h1p11 hd2 (norm_nonneg _) zero_le_two
      have hnn : 0 ≤ (C_phi + C_δ) * η ^ 7 := by positivity
      linarith
    calc _ ≤ (2 * (C_phi + C_δ + C_s) * η ^ 7) / (1 / 2) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hdet_lb
      _ = 4 * (C_phi + C_δ + C_s) * η ^ 7 := by ring

end UniformRemBounds

end AttractingTori.Proofs.AveragingDefect
