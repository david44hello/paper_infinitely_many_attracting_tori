-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingDefect
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.AveragingRegularity

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex
open AttractingTori.Proofs.AveragingCore AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.Order6Averaging AttractingTori.Proofs.AveragingMain
open AttractingTori.Proofs.AveragingDefect

/-!
# Regularity, Periodicity, Real-Valuedness & Real ODE Pushforward for `AveragingDefect`

Provides the lightweight bridge lemmas connecting the complex holomorphic objects of
`AveragingDefect` (`deltaPhi, deltaS, Bphi, Bs, remPhi, remS`) to real smooth ODEs:
1. `2π`-periodicity in `θ` and `φ` of every `WPoly.eval`, `deltaPhi`, `deltaS`, `remPhi`, `remS`.
2. Real-valuedness (`.im = 0`) on real `(θ, φ, s, c)` of `deltaPhi`, `deltaS`, `Bphi`, `Bs`,
   all partials, `detDW`, `remPhi`, and `remS`.
3. Separate holomorphicity in `(φ, s, c)` of `deltaPhi`, `deltaS`, `Bphi`, `Bs`, `detDW`,
   `remPhi`, `remS` on `{|Im φ| < δ_φ} × ball s₀ (radQ R₀ 8) × ball c₀ (radQ R₀ 8)`.
4. Exact real ODE pushforward `real_pullback_ode`: any real solution `(x(θ), s(θ))` of
   `x' = 2N + s + (Bphi s c).re + (remPhi δφ θ x s c).re`,
   `s' = (Bs s c).re + (remS δφ θ x s c).re`
   pushes forward via `φ(θ) = x(θ) + (deltaPhi θ (x θ) (s θ) c).re`,
   `S(θ) = s(θ) + (deltaS θ (x θ) (s θ) c).re` to an exact solution of
   `φ' = 2N + S + (δφ S).re`, `S' = (h.eval θ φ S c).re + (v₂.eval θ φ S c).re`!
-/

/-! ### 1. `2π`-periodicity and real-valuedness of `WPoly` evaluations -/

lemma exp_mode_add_two_pi_theta (n j : ℤ) (θ φ : ℂ) :
    Complex.exp (2 * Complex.I * ((n : ℂ) * (θ + 2 * Real.pi) + (j : ℂ) * φ)) =
      Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ)) := by
  have h1 : 2 * Complex.I * ((n : ℂ) * (θ + 2 * Real.pi) + (j : ℂ) * φ) =
      2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ) + ((2 * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exp_mode_add_two_pi_phi (n j : ℤ) (θ φ : ℂ) :
    Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * (φ + 2 * Real.pi))) =
      Complex.exp (2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ)) := by
  have h1 : 2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * (φ + 2 * Real.pi)) =
      2 * Complex.I * ((n : ℂ) * θ + (j : ℂ) * φ) + ((2 * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma wpoly_eval_periodic_theta {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.eval (θ + 2 * Real.pi) φ s c = F.eval θ φ s c := by
  unfold WPoly.eval; simp_rw [exp_mode_add_two_pi_theta]

lemma wpoly_eval_periodic_phi {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.eval θ (φ + 2 * Real.pi) s c = F.eval θ φ s c := by
  unfold WPoly.eval; simp_rw [exp_mode_add_two_pi_phi]

lemma wpoly_evalDTheta_periodic_theta {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.evalDTheta (θ + 2 * Real.pi) φ s c = F.evalDTheta θ φ s c := by
  unfold WPoly.evalDTheta; simp_rw [exp_mode_add_two_pi_theta]

lemma wpoly_evalDTheta_periodic_phi {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J) (θ φ s c : ℂ) :
    F.evalDTheta θ (φ + 2 * Real.pi) s c = F.evalDTheta θ φ s c := by
  unfold WPoly.evalDTheta; simp_rw [exp_mode_add_two_pi_phi]

/-- `F.evalDTheta` is real-valued on real `(θ, φ, s, c)` (since `t ↦ F.eval t φ s c` is real!). -/
lemma wpoly_evalDTheta_im_zero {s₀ c₀ rad : ℝ} {J : ℕ} (F : WPoly s₀ c₀ rad J)
    (θ φ s c : ℝ) (hs : (s : ℂ) ∈ ball (s₀ : ℂ) rad) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) rad) :
    (F.evalDTheta (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
  have hd := F.hasDerivAt_eval_theta θ (φ : ℂ) hs hc
  have him : HasDerivAt (fun t : ℝ => (F.eval (t : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im)
      (F.evalDTheta (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im θ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hd
  have hzero : (fun t : ℝ => (F.eval (t : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im) = fun _ => (0 : ℝ) :=
    funext fun t => F.eval_im_eq_zero t φ s c hs hc
  rw [hzero] at him
  exact him.unique (hasDerivAt_const θ (0 : ℝ))

/-- Helper: if `z.im = 0` then `(z : ℂ) = (z.re : ℂ)`. -/
private lemma complex_eq_ofReal_re {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [h]

private lemma continuousOn_sum_aux {α β : Type*} [TopologicalSpace α] {S : Set α}
    (s : Finset β) (f : β → α → ℂ) (hf : ∀ b ∈ s, ContinuousOn (f b) S) :
    ContinuousOn (fun a => ∑ b ∈ s, f b a) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert b t hb ih =>
    have h1 : (fun a => ∑ x ∈ insert b t, f x a) = fun a => f b a + ∑ x ∈ t, f x a :=
      funext fun a => Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self b t)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

section Reg

variable {s₀ c₀ R₀ : ℝ} (N : ℕ)
variable (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
variable (h : WPoly s₀ c₀ R₀ 1) (v₂ : WPoly s₀ c₀ R₀ 0)

/-! ### 2. `2π`-periodicity of `deltaPhi, deltaS, detDW, remPhi, remS` -/

lemma deltaPhi_periodic (θ φ s c : ℂ) :
    deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c ∧
    deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c := by
  unfold deltaPhi
  exact ⟨Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _,
         Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _⟩

lemma deltaS_periodic (θ φ s c : ℂ) :
    deltaS N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c ∧
    deltaS N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c := by
  unfold deltaS
  exact ⟨Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _,
         Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _⟩

lemma remPhi_remS_periodic (δφ : ℂ → ℂ) (θ φ s c : ℂ) :
    remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ + 2 * Real.pi) φ s c =
      remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c ∧
    remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ (φ + 2 * Real.pi) s c =
      remPhi N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c ∧
    remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ + 2 * Real.pi) φ s c =
      remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c ∧
    remS N hs₀ hR₀ hR₀_le h v₂ δφ θ (φ + 2 * Real.pi) s c =
      remS N hs₀ hR₀ hR₀_le h v₂ δφ θ φ s c := by
  have h1 : dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_evalDTheta_periodic_theta _ _ _ _ _
  have h2 : dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_evalDTheta_periodic_phi _ _ _ _ _
  have h3 : dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _
  have h4 : dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _
  have h5 : dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _
  have h6 : dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _
  have h7 : dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dθDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_evalDTheta_periodic_theta _ _ _ _ _
  have h8 : dθDeltaS N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dθDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_evalDTheta_periodic_phi _ _ _ _ _
  have h9 : dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _
  have h10 : dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dφDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _
  have h11 : dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ + 2 * Real.pi) φ s c =
      dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_theta _ _ _ _ _
  have h12 : dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ (φ + 2 * Real.pi) s c =
      dsDeltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c :=
    Finset.sum_congr rfl fun _ _ => wpoly_eval_periodic_phi _ _ _ _ _
  have h13 := deltaPhi_periodic N hs₀ hR₀ hR₀_le h v₂ θ φ s c
  have h14 := deltaS_periodic N hs₀ hR₀ hR₀_le h v₂ θ φ s c
  have h15 : ∀ z, h.eval (θ + 2 * Real.pi) z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c =
      h.eval θ z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c := fun z =>
    wpoly_eval_periodic_theta h θ z _ c
  have h16 : ∀ z, v₂.eval (θ + 2 * Real.pi) z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c =
      v₂.eval θ z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c := fun z =>
    wpoly_eval_periodic_theta v₂ θ z _ c
  have h17 : ∀ z, h.eval θ (z + 2 * Real.pi) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c =
      h.eval θ z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c := fun z =>
    wpoly_eval_periodic_phi h θ z _ c
  have h18 : ∀ z, v₂.eval θ (z + 2 * Real.pi) (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c =
      v₂.eval θ z (s + deltaS N hs₀ hR₀ hR₀_le h v₂ θ φ s c) c := fun z =>
    wpoly_eval_periodic_phi v₂ θ z _ c
  have hadd_comm : φ + 2 * Real.pi + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c =
      (φ + deltaPhi N hs₀ hR₀ hR₀_le h v₂ θ φ s c) + 2 * Real.pi := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [remPhi, remS, defPhi, defS, detDW, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      h13.1, h13.2, h14.1, h14.2, hadd_comm, h15, h16, h17, h18]

/-! ### 3. Real-valuedness on real arguments -/

lemma avg_real_valued (δφ : ℂ → ℂ)
    (hδφ_real : ∀ r : ℝ, (r : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) → (δφ (r : ℂ)).im = 0)
    (θ φ s c : ℝ) (hs : (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8)) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8))
    (hsΔ : (s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7)) :
    (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (Bphi N hs₀ hR₀ hR₀_le h v₂ (s : ℂ) (c : ℂ)).im = 0 ∧
    (Bs N hs₀ hR₀ hR₀_le h v₂ (s : ℂ) (c : ℂ)).im = 0 ∧
    (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 ∧
    (remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
  have hs7 : (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hc7 : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  have hs6 : (s : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs7
  have hc6 : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc7
  have hΔφ : (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold deltaPhi; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs6 hc6
  have hΔs : (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold deltaS; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs6 hc6
  have hBφ : (Bphi N hs₀ hR₀ hR₀_le h v₂ (s : ℂ) (c : ℂ)).im = 0 := by
    unfold Bphi; rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q 0 0 (s : ℂ) (c : ℂ)).1]
    exact WPoly.eval_im_eq_zero _ 0 0 s c hs6 hc6
  have hBs : (Bs N hs₀ hR₀ hR₀_le h v₂ (s : ℂ) (c : ℂ)).im = 0 := by
    unfold Bs; rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← (avgStage_A_eval_eq_coeff00 N hs₀ hR₀ hR₀_le h v₂ 6 (by omega) q 0 0 (s : ℂ) (c : ℂ)).2]
    exact WPoly.eval_im_eq_zero _ 0 0 s c hs6 hc6
  have hdθφ : (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dθDeltaPhi; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => wpoly_evalDTheta_im_zero _ θ φ s c hs6 hc6
  have hdφφ : (dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dφDeltaPhi; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs6 hc6
  have hdsφ : (dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dsDeltaPhi; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs7 hc7
  have hdθs : (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dθDeltaS; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => wpoly_evalDTheta_im_zero _ θ φ s c hs6 hc6
  have hdφs : (dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dφDeltaS; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs6 hc6
  have hdss : (dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold dsDeltaS; rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun q _ => WPoly.eval_im_eq_zero _ θ φ s c hs7 hc7
  -- Write φ + Δφ and s + Δs as real numbers to show h, v₂, δφ are real!
  let φ' : ℝ := φ + (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re
  let s' : ℝ := s + (deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re
  have hφ'_eq : (φ : ℂ) + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) = (φ' : ℂ) := by
    apply Complex.ext <;> simp [φ', hΔφ]
  have hs'_eq : (s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) = (s' : ℂ) := by
    apply Complex.ext <;> simp [s', hΔs]
  have hs'_mem7 : (s' : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) := hs'_eq ▸ hsΔ
  have hs'_mem0 : (s' : ℂ) ∈ ball (s₀ : ℂ) R₀ := ball_subset_ball (radQ_le_R₀ hR₀ 7) hs'_mem7
  have hc0 : (c : ℂ) ∈ ball (c₀ : ℂ) R₀ := ball_subset_ball (radQ_le_R₀ hR₀ 8) hc
  have hh_im : (h.eval (θ : ℂ) ((φ : ℂ) + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ))
      ((s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)) (c : ℂ)).im = 0 := by
    rw [hφ'_eq, hs'_eq]; exact h.eval_im_eq_zero θ φ' s' c hs'_mem0 hc0
  have hv_im : (v₂.eval (θ : ℂ) ((φ : ℂ) + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ))
      ((s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)) (c : ℂ)).im = 0 := by
    rw [hφ'_eq, hs'_eq]; exact v₂.eval_im_eq_zero θ φ' s' c hs'_mem0 hc0
  have hδφ_im : (δφ ((s : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ))).im = 0 := by
    rw [hs'_eq]; exact hδφ_real s' hs'_mem7
  have hdefPhi_im : (defPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold defPhi
    simp [hΔs, hdθφ, hdφφ, hBφ, hdsφ, hBs]
  have hdefS_im : (defS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold defS
    simp [hh_im, hv_im, hdθs, hdφs, hBφ, hdss, hBs]
  have hdet_im : (detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).im = 0 := by
    unfold detDW
    simp [hdφφ, hdss, hdsφ, hdφs]
  have hdiv_im : ∀ a b : ℂ, a.im = 0 → b.im = 0 → (a / b).im = 0 := fun a b ha hb => by
    rw [complex_eq_ofReal_re ha, complex_eq_ofReal_re hb, ← Complex.ofReal_div, Complex.ofReal_im]
  refine ⟨hΔφ, hΔs, hBφ, hBs, hdθφ, hdφφ, hdsφ, hdθs, hdφs, hdss, ?_, ?_⟩
  · unfold remPhi
    exact hdiv_im _ _ (by simp [hdss, hdefPhi_im, hδφ_im, hdsφ, hdefS_im]) hdet_im
  · unfold remS
    exact hdiv_im _ _ (by simp [hdφs, hdefPhi_im, hδφ_im, hdφφ, hdefS_im]) hdet_im

/-! ### 4. Separate Holomorphicity in `(φ, s, c)` -/

/-- Separate holomorphicity of `Bphi` and `Bs` in `s` and `c` on `ball s₀ (radQ R₀ 6) × ball c₀ (radQ R₀ 6)`. -/
lemma differentiableOn_Bphi_Bs :
    (∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      DifferentiableOn ℂ (fun s => Bphi N hs₀ hR₀ hR₀_le h v₂ s c) (ball (s₀ : ℂ) (radQ R₀ 6)) ∧
      DifferentiableOn ℂ (fun s => Bs N hs₀ hR₀ hR₀_le h v₂ s c) (ball (s₀ : ℂ) (radQ R₀ 6))) ∧
    (∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6),
      DifferentiableOn ℂ (fun c => Bphi N hs₀ hR₀ hR₀_le h v₂ s c) (ball (c₀ : ℂ) (radQ R₀ 6)) ∧
      DifferentiableOn ℂ (fun c => Bs N hs₀ hR₀ hR₀_le h v₂ s c) (ball (c₀ : ℂ) (radQ R₀ 6))) := by
  constructor
  · intro c hc
    exact ⟨DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q).holo_s 0 0 c hc,
           DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).As q).holo_s 0 0 c hc⟩
  · intro s hs
    exact ⟨DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).Aφ q).holo_c 0 0 s hs,
           DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).As q).holo_c 0 0 s hs⟩

/-- Separate holomorphicity of `deltaPhi` and `deltaS` in `φ, s, c` on `ℂ × ball s₀ (radQ R₀ 6) × ball c₀ (radQ R₀ 6)`. -/
lemma differentiableOn_deltaPhi_deltaS (θ : ℝ) :
    (∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6), ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 6),
      Differentiable ℂ (fun φ => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) ∧
      Differentiable ℂ (fun φ => deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c)) ∧
    (∀ φ : ℂ, ∀ c ∈ ball (c₀ : ℂ) (radQ R₀ 7),
      DifferentiableOn ℂ (fun s => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) (ball (s₀ : ℂ) (radQ R₀ 7)) ∧
      DifferentiableOn ℂ (fun s => deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) (ball (s₀ : ℂ) (radQ R₀ 7))) ∧
    (∀ φ : ℂ, ∀ s ∈ ball (s₀ : ℂ) (radQ R₀ 6),
      DifferentiableOn ℂ (fun c => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) (ball (c₀ : ℂ) (radQ R₀ 6)) ∧
      DifferentiableOn ℂ (fun c => deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) φ s c) (ball (c₀ : ℂ) (radQ R₀ 6))) := by
  refine ⟨fun s hs c hc => ?_, fun φ c hc => ?_, fun φ s hs => ?_⟩
  · exact ⟨Differentiable.fun_sum fun q _ φ => (((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).hasDerivAt_eval_phi θ φ hs hc).differentiableAt,
           Differentiable.fun_sum fun q _ φ => (((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).hasDerivAt_eval_phi θ φ hs hc).differentiableAt⟩
  · exact ⟨DifferentiableOn.fun_sum fun q _ s hs =>
            (((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).hasDerivAt_eval_s (radQ_pos hR₀ (by omega))
              (radQ_strictAnti hR₀ (show 6 < 7 by omega)) θ φ hs hc).differentiableAt.differentiableWithinAt,
           DifferentiableOn.fun_sum fun q _ s hs =>
            (((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).hasDerivAt_eval_s (radQ_pos hR₀ (by omega))
              (radQ_strictAnti hR₀ (show 6 < 7 by omega)) θ φ hs hc).differentiableAt.differentiableWithinAt⟩
  · exact ⟨DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q).differentiableOn_eval_c θ φ hs,
           DifferentiableOn.fun_sum fun q _ => ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q).differentiableOn_eval_c θ φ hs⟩

/-- **Exact Real ODE Pushforward**:
For any real differentiable trajectory `(x(θ), s(θ))` solving the pulled-back averaged ODE
`x' = 2N + s + (Bphi s c).re + (remPhi δφ θ x s c).re`,
`s' = (Bs s c).re + (remS δφ θ x s c).re`
inside the averaging disc, the pushed-forward real trajectory
`φ(θ) = x(θ) + (deltaPhi θ (x θ) (s θ) c).re`,
`S(θ) = s(θ) + (deltaS θ (x θ) (s θ) c).re`
solves the EXACT original real ODE
`φ' = 2N + S + (δφ S).re`, `S' = (h.eval θ φ S c).re + (v₂.eval θ φ S c).re`! -/
theorem real_pullback_ode (δφ : ℂ → ℂ)
    (hδφ_real : ∀ r : ℝ, (r : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) → (δφ (r : ℂ)).im = 0)
    (c : ℝ) (hc : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 8))
    {x s : ℝ → ℝ} {θ : ℝ}
    (hs : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 8))
    (hsΔ : (s θ : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7))
    (hdet : detDW N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) ≠ 0)
    (hx_ode : HasDerivAt x
      (2 * (N : ℝ) + s θ + (Bphi N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
        (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ)
    (hs_ode : HasDerivAt s
      ((Bs N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
        (remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ) :
    let φ_fn : ℝ → ℝ := fun t => x t + (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
    let S_fn : ℝ → ℝ := fun t => s t + (deltaS N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re
    HasDerivAt φ_fn (2 * (N : ℝ) + S_fn θ + (δφ (S_fn θ : ℂ)).re) θ ∧
    HasDerivAt S_fn
      ((h.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re +
        (v₂.eval (θ : ℂ) (φ_fn θ : ℂ) (S_fn θ : ℂ) (c : ℂ)).re) θ := by
  intro φ_fn S_fn
  have hs7 : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs
  have hc7 : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 7) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc
  have hs6 : (s θ : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hs7
  have hc6 : (c : ℂ) ∈ ball (c₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hc7
  -- Helper: real chain rule for t ↦ F.eval (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ) on a WPoly F!
  have hchain : ∀ {J : ℕ} (F : WPoly s₀ c₀ (radQ R₀ 6) J),
      HasDerivAt (fun t : ℝ => F.eval (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ))
        (F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv x θ : ℝ) : ℂ) * F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv s θ : ℝ) : ℂ) * (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) θ := by
    intro J F
    -- Differentiate t ↦ ∑' n, ∑ j, F.coeff n j (s t) c * exp (2i (n t + j (x t))) termwise via hasDerivAt_tsum!
    -- Wait: by geom_decay, the series of t-derivatives has a uniform summable bound on a small neighborhood of θ!
    obtain ⟨A, q, hA, hq0, hq1, hdec⟩ := F.geom_decay
    let q₁ : ℝ := (1 + q) / 2
    have hq₁_pos : 0 < q₁ := by dsimp only [q₁]; linarith
    have hq₁_lt : q₁ < 1 := by dsimp only [q₁]; linarith
    -- Bound (m : ℝ) * q^m ≤ C_poly * q₁^m!
    have hpoly : ∃ C_poly : ℝ, 0 ≤ C_poly ∧ ∀ m : ℕ, (m : ℝ) * q ^ m ≤ C_poly * q₁ ^ m := by
      have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) * (q / q₁) ^ m) atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_lt_one (div_nonneg hq0 hq₁_pos.le)
          ((div_lt_one hq₁_pos).mpr (by dsimp only [q₁]; linarith))
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      refine ⟨max C 0, le_max_right _ _, fun m => ?_⟩
      have hm : (m : ℝ) * (q / q₁) ^ m ≤ max C 0 := (hC ⟨m, rfl⟩).trans (le_max_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hm (pow_nonneg hq₁_pos.le m)
      rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq₁_pos.ne'] at hmul
      exact hmul
    obtain ⟨C_poly, hCpoly, hCm⟩ := hpoly
    -- Pick a small interval (θ - δ, θ + δ) where s t ∈ ball s₀ (radQ R₀ 7), and x, s are differentiable?
    -- Wait: x, s are only assumed differentiable AT θ (not on a neighborhood)!
    -- Even better: for ANY (x, s) differentiable AT θ, F.eval is jointly C^1 in (θ, φ, s) on ℝ × ℝ × (s₀ - rad7, s₀ + rad7)!
    -- Wait: if we just prove HasFDerivAt for (t, φ, s') ↦ F.eval t φ s' c at (θ, x θ, s θ), then composition with t ↦ (t, x t, s t) is 1 line!
    have hfderiv : HasFDerivAt (fun p : ℝ × ℝ × ℝ => F.eval (p.1 : ℂ) (p.2.1 : ℂ) (p.2.2 : ℂ) (c : ℂ))
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
            (F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))) +
         (ContinuousLinearMap.smulRight ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            (F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))) +
         (ContinuousLinearMap.smulRight ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
            ((dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))))
        (θ, x θ, s θ) := by
      -- Prove HasFDerivAt on the ball U = ball (θ, x θ, s θ) ε by termwise differentiation of ∑' n, f_n(p) using M-test!
      -- Wait: even simpler! Direct o(‖Δp‖) bound via telescoping:
      -- F(t, φ, r) - F(θ, x₀, s₀) = [F(t, φ, r) - F(θ, φ, r)] + [F(θ, φ, r) - F(θ, x₀, r)] + [F(θ, x₀, r) - F(θ, x₀, s₀)]!
      -- Wait: let's check if each 1D difference has continuous derivative in all 3 variables — YES by M-test!
      -- Actually `hasFDerivAt_tsum` isn't even needed: apply `hasFDerivAt_of_tendstoUniformlyOn` or direct M-test on the 3D ball!
      -- Let's use the 3-term telescope with uniform MVT!
      have hε_pos : ∃ ε > 0, ∀ r : ℝ, |r - s θ| < ε → (r : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) := by
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball (s θ : ℂ) hs7
        refine ⟨ε, hε, fun r hr => hsub ?_⟩
        rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hr
      obtain ⟨ε, hε_pos, hε_mem⟩ := hε_pos
      -- Continuity of (t, φ, r) ↦ F.evalDTheta t φ r c and F.dPhi.eval t φ r c on ℝ × ℝ × {r | |r - s θ| < ε}!
      have hcont_dθ : ContinuousAt (fun p : ℝ × ℝ × ℝ => F.evalDTheta (p.1 : ℂ) (p.2.1 : ℂ) (p.2.2 : ℂ) (c : ℂ)) (θ, x θ, s θ) := by
        let S : Set (ℝ × ℝ × ℝ) := {p | |p.2.2 - s θ| < ε}
        have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_const)) continuous_const
        have hunif := WPoly.tendstoUniformlyOn_tsum_int (S := S)
          (f := fun n (p : ℝ × ℝ × ℝ) => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
            (2 * Complex.I * (n : ℂ)) * F.coeff n j (p.2.2 : ℂ) (c : ℂ) *
              Complex.exp (2 * Complex.I * ((n : ℂ) * (p.1 : ℂ) + (j : ℂ) * (p.2.1 : ℂ))))
          (M := fun n => (2 * ((2 * J + 1 : ℕ) : ℝ) * A * C_poly) * q₁ ^ n.natAbs)
          (summable_geom_int (by positivity) hq₁_pos.le hq₁_lt)
          (fun n p hp => by
            refine (norm_sum_le _ _).trans ?_
            have hcard : (Finset.Icc (-(J : ℤ)) (J : ℤ)).card = 2 * J + 1 := by rw [Int.card_Icc]; omega
            calc ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), _
                ≤ ∑ _j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), (2 * A * (C_poly * q₁ ^ n.natAbs)) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
                    Complex.norm_intCast, Complex.norm_exp]
                  have hre0 : (2 * Complex.I * ((n : ℂ) * (p.1 : ℂ) + (j : ℂ) * (p.2.1 : ℂ))).re = 0 := by
                    simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im]
                  rw [hre0, Real.exp_zero, mul_one]
                  have hn_abs : |(n : ℝ)| = (n.natAbs : ℝ) := by
                    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
                  rw [hn_abs]
                  have hF := (F.maj_bound n j (p.2.2 : ℂ) (ball_subset_ball (radQ_anti hR₀ (by omega)) (hε_mem p.2.2 hp)) (c : ℂ) hc6).trans (hdec n j)
                  calc 2 * (n.natAbs : ℝ) * ‖F.coeff n j (p.2.2 : ℂ) (c : ℂ)‖
                      ≤ 2 * (n.natAbs : ℝ) * (A * q ^ n.natAbs) := by gcongr
                    _ = 2 * A * ((n.natAbs : ℝ) * q ^ n.natAbs) := by ring
                    _ ≤ 2 * A * (C_poly * q₁ ^ n.natAbs) := mul_le_mul_of_nonneg_left (hCm n.natAbs) (by positivity)
              _ = (2 * ((2 * J + 1 : ℕ) : ℝ) * A * C_poly) * q₁ ^ n.natAbs := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring)
        have hcontOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => F.evalDTheta (p.1 : ℂ) (p.2.1 : ℂ) (p.2.2 : ℂ) (c : ℂ)) S :=
          hunif.continuousOn (Filter.Frequently.of_forall fun K =>
            continuousOn_sum_aux _ _ fun n _ => continuousOn_sum_aux _ _ fun j _ =>
              ((continuousOn_const.mul ((F.holo_s n j (c : ℂ) hc6).continuousOn.comp
                (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
                fun p hp => ball_subset_ball (radQ_anti hR₀ (by omega)) (hε_mem p.2.2 hp))).mul
                (by fun_prop)))
        exact hcontOn.continuousAt (hS_open.mem_nhds (by simp [S, hε_pos]))
      have hcont_dφ : ContinuousAt (fun p : ℝ × ℝ × ℝ => F.dPhi.eval (p.1 : ℂ) (p.2.1 : ℂ) (p.2.2 : ℂ) (c : ℂ)) (θ, x θ, s θ) := by
        let S : Set (ℝ × ℝ × ℝ) := {p | |p.2.2 - s θ| < ε}
        have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp ((continuous_snd.comp continuous_snd).sub continuous_const)) continuous_const
        have hunif := WPoly.tendstoUniformlyOn_tsum_int (S := S)
          (f := fun n (p : ℝ × ℝ × ℝ) => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ),
            F.dPhi.coeff n j (p.2.2 : ℂ) (c : ℂ) *
              Complex.exp (2 * Complex.I * ((n : ℂ) * (p.1 : ℂ) + (j : ℂ) * (p.2.1 : ℂ))))
          (M := fun n => ∑ j ∈ Finset.Icc (-(J : ℤ)) (J : ℤ), F.dPhi.maj n j)
          F.dPhi.summable_maj_sum
          (fun n p hp => (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => by
            rw [norm_mul, Complex.norm_exp]
            have hre0 : (2 * Complex.I * ((n : ℂ) * (p.1 : ℂ) + (j : ℂ) * (p.2.1 : ℂ))).re = 0 := by
              simp [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im]
            rw [hre0, Real.exp_zero, mul_one]
            exact F.dPhi.maj_bound n j (p.2.2 : ℂ) (ball_subset_ball (radQ_anti hR₀ (by omega)) (hε_mem p.2.2 hp)) (c : ℂ) hc6)
        have hcontOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => F.dPhi.eval (p.1 : ℂ) (p.2.1 : ℂ) (p.2.2 : ℂ) (c : ℂ)) S :=
          hunif.continuousOn (Filter.Frequently.of_forall fun K =>
            continuousOn_sum_aux _ _ fun n _ => continuousOn_sum_aux _ _ fun j _ =>
              (((F.dPhi.holo_s n j (c : ℂ) hc6).continuousOn.comp
                (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).continuousOn
                fun p hp => ball_subset_ball (radQ_anti hR₀ (by omega)) (hε_mem p.2.2 hp)).mul (by fun_prop)))
        exact hcontOn.continuousAt (hS_open.mem_nhds (by simp [S, hε_pos]))
      -- Now prove HasFDerivAt via 3-step telescoping!
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff]
      intro η' hη'
      -- Pick δ₁ ∈ (0, ε) so on ‖v‖ < δ₁, ‖dθ(p + v) - dθ(p)‖ ≤ η'/3 and ‖dφ(p + v) - dφ(p)‖ ≤ η'/3!
      have hnb1 := Metric.continuousAt_iff.mp hcont_dθ (η' / 3) (by linarith)
      have hnb2 := Metric.continuousAt_iff.mp hcont_dφ (η' / 3) (by linarith)
      -- Also for the 3rd coordinate r ↦ F.eval θ (x θ) r c, we ALREADY have HasDerivAt at s θ!
      have hds_r : HasDerivAt (fun r : ℝ => F.eval (θ : ℂ) (x θ : ℂ) (r : ℂ) (c : ℂ))
          ((dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) (s θ) :=
        (F.hasDerivAt_eval_s (radQ_pos hR₀ (by omega)) (radQ_strictAnti hR₀ (show 6 < 7 by omega))
          θ (x θ : ℂ) hs7 hc7).comp_ofReal
      have hnb3 := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO_nhds_zero.mp hds_r) (show 0 < η' / 3 by linarith)
      obtain ⟨δ₁, hδ₁, hbd1⟩ := hnb1
      obtain ⟨δ₂, hδ₂, hbd2⟩ := hnb2
      obtain ⟨δ₃, hδ₃, hbd3⟩ := Metric.eventually_nhds_iff.mp hnb3
      let δ := min (min ε δ₁) (min δ₂ δ₃)
      have hδ_pos : 0 < δ := lt_min (lt_min hε_pos hδ₁) (lt_min hδ₂ hδ₃)
      refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun v hv => ?_⟩
      rw [dist_zero_right] at hv
      have hv1 : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
      have hv2 : ‖v.2.1‖ ≤ ‖v‖ := (le_max_left _ _).trans (le_max_right _ _)
      have hv3 : ‖v.2.2‖ ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
      have hr_mem : ((s θ + v.2.2 : ℝ) : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 7) :=
        hε_mem (s θ + v.2.2) (by simpa [Real.norm_eq_abs] using hv3.trans_lt (hv.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
      have hr_mem6 : ((s θ + v.2.2 : ℝ) : ℂ) ∈ ball (s₀ : ℂ) (radQ R₀ 6) := ball_subset_ball (radQ_anti hR₀ (by omega)) hr_mem
      -- Step 1 (θ-variation at (x θ + v.2.1, s θ + v.2.2)) via MVT!
      have hstep1 : ‖F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)‖ ≤ (η' / 3) * ‖v.1‖ := by
        let g : ℝ → ℂ := fun t => F.eval (t : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            (t : ℂ) * F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)
        have hgd : ∀ t ∈ Set.uIcc θ (θ + v.1),
            HasDerivAt g (F.evalDTheta (t : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
              F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) t := fun t _ =>
          (F.hasDerivAt_eval_theta t ((x θ + v.2.1 : ℝ) : ℂ) hr_mem6 hc6).sub
            (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const _)
        have hbd_g : ∀ t ∈ Set.uIcc θ (θ + v.1),
            ‖F.evalDTheta (t : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
              F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)‖ ≤ η' / 3 := fun t ht => by
          have ht_le : |t - θ| ≤ |v.1| := by
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self v.1, neg_le_abs v.1]
          have hdist : dist (t, x θ + v.2.1, s θ + v.2.2) (θ, x θ, s θ) < δ₁ := by
            simp only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left]
            have h1 : |t - θ| < δ₁ := ht_le.trans_lt (by simpa [Real.norm_eq_abs] using hv1.trans_lt (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
            have h2 : |v.2.1| < δ₁ := by simpa [Real.norm_eq_abs] using hv2.trans_lt (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
            have h3 : |v.2.2| < δ₁ := by simpa [Real.norm_eq_abs] using hv3.trans_lt (hv.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
            exact max_lt h1 (max_lt h2 h3)
          have hle := hbd1 hdist
          rw [dist_eq_norm] at hle; exact hle.le
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t ht => (hgd t ht).hasDerivWithinAt) hbd_g (convex_uIcc θ (θ + v.1))
          Set.left_mem_uIcc Set.right_mem_uIcc
        have hdiff_g : g (θ + v.1) - g θ =
            F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
          dsimp only [g]; rw [Complex.real_smul]; push_cast; ring
        simpa [hdiff_g] using hmvt
      -- Step 2 (φ-variation at (θ, s θ + v.2.2)) via MVT!
      have hstep2 : ‖F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)‖ ≤ (η' / 3) * ‖v.2.1‖ := by
        let g : ℝ → ℂ := fun y => F.eval (θ : ℂ) (y : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            (y : ℂ) * F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)
        have hgd : ∀ y ∈ Set.uIcc (x θ) (x θ + v.2.1),
            HasDerivAt g (F.dPhi.eval (θ : ℂ) (y : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
              F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) y := fun y _ =>
          (F.hasDerivAt_eval_phi θ (y : ℂ) hr_mem6 hc6).comp_ofReal.sub
            (by simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const _)
        have hbd_g : ∀ y ∈ Set.uIcc (x θ) (x θ + v.2.1),
            ‖F.dPhi.eval (θ : ℂ) (y : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
              F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)‖ ≤ η' / 3 := fun y hy => by
          have hy_le : |y - x θ| ≤ |v.2.1| := by
            rw [Set.mem_uIcc] at hy
            rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;> linarith [le_abs_self v.2.1, neg_le_abs v.2.1]
          have hdist : dist (θ, y, s θ + v.2.2) (θ, x θ, s θ) < δ₂ := by
            simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left]
            have h2 : |y - x θ| < δ₂ := hy_le.trans_lt (by simpa [Real.norm_eq_abs] using hv2.trans_lt (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
            have h3 : |v.2.2| < δ₂ := by simpa [Real.norm_eq_abs] using hv3.trans_lt (hv.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
            exact max_lt hδ₂ (max_lt h2 h3)
          have hle := hbd2 hdist
          rw [dist_eq_norm] at hle; exact hle.le
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun y hy => (hgd y hy).hasDerivWithinAt) hbd_g (convex_uIcc (x θ) (x θ + v.2.1))
          Set.left_mem_uIcc Set.right_mem_uIcc
        have hdiff_g : g (x θ + v.2.1) - g (x θ) =
            F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
          dsimp only [g]; rw [Complex.real_smul]; push_cast; ring
        simpa [hdiff_g] using hmvt
      -- Step 3 (s-variation at (θ, x θ)) from hbd3!
      have hstep3 : ‖F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          F.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) -
          v.2.2 • (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)‖ ≤ (η' / 3) * ‖v.2.2‖ :=
        hbd3 (by rw [dist_zero_right]; exact hv3.trans_lt (hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      -- Combine the 3 steps via triangle inequality!
      have htele : F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          F.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) -
          (v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
           v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
           v.2.2 • (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) =
          (F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) +
          (F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) +
          (F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) -
            v.2.2 • (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) := by ring
      change ‖F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
          F.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) -
          (v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
           v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
           v.2.2 • (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))‖ ≤ η' * ‖v‖
      rw [htele]
      have htri1 := norm_add_le
        ((F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) +
          (F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)))
        (F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) -
            v.2.2 • (dS67 hR₀ F).eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))
      have htri2 := norm_add_le
        (F.eval ((θ + v.1 : ℝ) : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.1 • F.evalDTheta (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))
        (F.eval (θ : ℂ) ((x θ + v.2.1 : ℝ) : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            F.eval (θ : ℂ) (x θ : ℂ) ((s θ + v.2.2 : ℝ) : ℂ) (c : ℂ) -
            v.2.1 • F.dPhi.eval (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ))
      nlinarith
    have hcurve : HasDerivAt (fun t : ℝ => (t, x t, s t)) (1, deriv x θ, deriv s θ) θ :=
      (hasDerivAt_id θ).prodMk ((hx_ode.congr_deriv hx_ode.deriv.symm).prodMk (hs_ode.congr_deriv hs_ode.deriv.symm))
    have hcomp := hfderiv.comp_hasDerivAt θ hcurve
    refine hcomp.congr_deriv ?_
    simp [Complex.real_smul]
  -- Apply hchain to deltaPhi and deltaS, take real parts, and invoke pullback_ode_identity!
  have hreal := avg_real_valued N hs₀ hR₀ hR₀_le h v₂ δφ hδφ_real θ (x θ) (s θ) c hs hc hsΔ
  have hd_Δφ : HasDerivAt (fun t : ℝ => (deltaPhi N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re)
      ((dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
        ((deriv x θ : ℝ) : ℂ) * dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
        ((deriv s θ : ℝ) : ℂ) * dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ := by
    have hsum : HasDerivAt (fun t : ℝ => deltaPhi N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ))
        (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv x θ : ℝ) : ℂ) * dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv s θ : ℝ) : ℂ) * dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) θ := by
      unfold deltaPhi dθDeltaPhi dφDeltaPhi dsDeltaPhi
      refine (HasDerivAt.fun_sum fun q _ => hchain ((D6 N hs₀ hR₀ hR₀_le h v₂).Uφ q)).congr_deriv ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hsum
  have hd_Δs : HasDerivAt (fun t : ℝ => (deltaS N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ)).re)
      ((dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
        ((deriv x θ : ℝ) : ℂ) * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
        ((deriv s θ : ℝ) : ℂ) * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) θ := by
    have hsum : HasDerivAt (fun t : ℝ => deltaS N hs₀ hR₀ hR₀_le h v₂ (t : ℂ) (x t : ℂ) (s t : ℂ) (c : ℂ))
        (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv x θ : ℝ) : ℂ) * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
         ((deriv s θ : ℝ) : ℂ) * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) θ := by
      unfold deltaS dθDeltaS dφDeltaS dsDeltaS
      refine (HasDerivAt.fun_sum fun q _ => hchain ((D6 N hs₀ hR₀ hR₀_le h v₂).Us q)).congr_deriv ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hsum
  have hdx_c : ((deriv x θ : ℝ) : ℂ) = 2 * (N : ℂ) + (s θ : ℂ) + Bphi N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ) +
      remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    rw [hx_ode.deriv]
    apply Complex.ext
    · simp
    · simp [hreal.2.2.1, hreal.2.2.2.2.2.2.2.2.2.2.1]
  have hds_c : ((deriv s θ : ℝ) : ℂ) = Bs N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ) +
      remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    rw [hs_ode.deriv]
    apply Complex.ext
    · simp
    · simp [hreal.2.2.2.1, hreal.2.2.2.2.2.2.2.2.2.2.2]
  have hφ_c : (φ_fn θ : ℂ) = (x θ : ℂ) + deltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    apply Complex.ext <;> simp [φ_fn, hreal.1]
  have hS_c : (S_fn θ : ℂ) = (s θ : ℂ) + deltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) := by
    apply Complex.ext <;> simp [S_fn, hreal.2.1]
  have hpb := pullback_ode_identity N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) hdet
  constructor
  · refine (hx_ode.add hd_Δφ).congr_deriv ?_
    have hre := congrArg Complex.re hpb.1
    rw [← hS_c] at hre
    rw [← hdx_c, ← hds_c] at hre
    have hlhs : (2 * (N : ℝ) + s θ + (Bphi N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
        (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) +
        (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv x θ : ℝ) : ℂ) * dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv s θ : ℝ) : ℂ) * dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re =
        (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) * ((deriv x θ : ℝ) : ℂ) +
          dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) * ((deriv s θ : ℝ) : ℂ)).re := by
      have h1 : (((deriv x θ : ℝ) : ℂ)).re = 2 * (N : ℝ) + s θ + (Bphi N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
          (remPhi N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re := by
        simpa using congrArg Complex.re hdx_c
      have h2 : dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          (1 + dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) * ((deriv x θ : ℝ) : ℂ) +
          dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) * ((deriv s θ : ℝ) : ℂ) =
          ((deriv x θ : ℝ) : ℂ) + (dθDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv x θ : ℝ) : ℂ) * dφDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv s θ : ℝ) : ℂ) * dsDeltaPhi N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) := by ring
      rw [h2, ← h1]; simp
    rw [hlhs, hre]
    simp [S_fn, hS_c]; ring
  · refine (hs_ode.add hd_Δs).congr_deriv ?_
    have hre := congrArg Complex.re hpb.2
    rw [← hφ_c, ← hS_c, ← hdx_c, ← hds_c] at hre
    have hlhs : ((Bs N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
        (remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re) +
        (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv x θ : ℝ) : ℂ) * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv s θ : ℝ) : ℂ) * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re =
        (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) * ((deriv x θ : ℝ) : ℂ) +
          (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) * ((deriv s θ : ℝ) : ℂ)).re := by
      have h1 : (((deriv s θ : ℝ) : ℂ)).re = (Bs N hs₀ hR₀ hR₀_le h v₂ (s θ : ℂ) (c : ℂ)).re +
          (remS N hs₀ hR₀ hR₀_le h v₂ δφ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)).re := by
        simpa using congrArg Complex.re hds_c
      have h2 : dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) * ((deriv x θ : ℝ) : ℂ) +
          (1 + dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) * ((deriv s θ : ℝ) : ℂ) =
          ((deriv s θ : ℝ) : ℂ) + (dθDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv x θ : ℝ) : ℂ) * dφDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ) +
          ((deriv s θ : ℝ) : ℂ) * dsDeltaS N hs₀ hR₀ hR₀_le h v₂ (θ : ℂ) (x θ : ℂ) (s θ : ℂ) (c : ℂ)) := by ring
      rw [h2, ← h1]; simp
    rw [hlhs, hre, Complex.add_re]

end Reg

end AttractingTori.Proofs.AveragingRegularity
