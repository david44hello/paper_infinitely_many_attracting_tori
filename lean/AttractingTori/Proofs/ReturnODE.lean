-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.GraphTransform
public import AttractingTori.Proofs.GraphTransformUpgrade
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.ReturnODE

open scoped ContDiff Topology BigOperators
open Set Metric Filter AttractingTori.Proofs.ODEFlows
  AttractingTori.Proofs.GraphTransform
  AttractingTori.Proofs.GraphTransformUpgrade

/-!
# Section 2c & 3: `2π`-Return Map Integration (`C^k` Perturbation Bounds) and Repelling Strip Inverse

This module provides:
1. **Faà di Bruno top-term splitting and difference estimates** (`iteratedFDeriv_comp_split_top`,
   `norm_iteratedFDeriv_comp_sub_comp_le`, `norm_iteratedFDeriv_comp_sub_comp_split_le`) and
   equivalence between `iterPDeriv` and `iteratedFDeriv` on `ℝ × ℝ`.
2. **Smooth forward-flow gluing and time-dependent Banach-space `C^K` flow perturbation bounds**
   (`hasDerivAt_iteratedFDeriv_param`, `exists_forward_flow_smooth`, `flow_iteratedFDeriv_bound`,
   `flow_iteratedFDeriv_diff_bound`).
3. **Part A (`§2c The return`)**: `autonomous_return_flow` and `full_return_map_perturbation`
   with bounds completely independent of the large base frequency `ω₀ = 2N`.
4. **Part B (`§3 The two return maps`)**: `repelling_strip_inverse`, constructing the exact `C^∞`
   inverse of a repelling strip map with explicit Jacobian and `C^K` derivative bounds.
-/

/-! ### 1. Faà di Bruno top-term splitting, difference bounds, and 2D partial derivative bridge -/

/-- The indiscrete ordered finpartition of `Fin n` (`n ≥ 1`) consisting of a single block of size `n`. -/
def indiscretePartition (n : ℕ) (hn : 1 ≤ n) : OrderedFinpartition n where
  length := 1
  partSize _ := n
  partSize_pos _ := hn
  emb _ := id
  emb_strictMono _ := strictMono_id
  parts_strictMono := Subsingleton.strictMono _
  disjoint i _ j _ h := (h (Subsingleton.elim i j)).elim
  cover m := ⟨0, m, rfl⟩

/-- Any strictly monotone function `Fin n → Fin n` is the identity. -/
private lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) : f = id := by
  have hge : ∀ k : ℕ, ∀ (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hlt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
  have hle : ∀ d : ℕ, ∀ (k : ℕ) (hk : k < n), n - 1 - k = d → (f ⟨k, hk⟩).val ≤ k := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hk_eq : k = n - 1 := by omega
      have := (f ⟨k, hk⟩).isLt
      omega
    | succ d ih =>
      intro k hk hd
      have hk1 : k + 1 < n := by omega
      have h1 := ih (k + 1) hk1 (by omega)
      have hlt : (f ⟨k, hk⟩).val < (f ⟨k + 1, hk1⟩).val :=
        hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
  ext ⟨k, hk⟩
  exact le_antisymm (hle (n - 1 - k) k hk rfl) (hge k hk)

lemma eq_indiscretePartition_of_length_eq_one {n : ℕ} (hn : 1 ≤ n) (c : OrderedFinpartition n)
    (hl : c.length = 1) : c = indiscretePartition n hn := by
  have hps0 : ∀ i : Fin c.length, c.partSize i = n := by
    intro i
    have hsurj : Function.Surjective (c.emb i) := by
      intro m
      obtain ⟨j, a, hja⟩ := c.cover m
      have hij : j = i := by ext; omega
      subst hij
      exact ⟨a, hja⟩
    have hbij : Function.Bijective (c.emb i) := ⟨(c.emb_strictMono i).injective, hsurj⟩
    simpa only [Fintype.card_fin] using Fintype.card_of_bijective hbij
  apply OrderedFinpartition.injective_embSigma n
  dsimp only [OrderedFinpartition.embSigma, indiscretePartition]
  refine Sigma.ext (Fin.ext hl) ?_
  cases c with
  | mk length partSize partSize_pos emb emb_strictMono parts_strictMono disjoint cover =>
    dsimp only at hl hps0 ⊢
    subst hl
    have hps_eq : partSize = fun _ : Fin 1 => n := funext hps0
    subst hps_eq
    have hemb_eq : emb = fun _ : Fin 1 => (id : Fin n → Fin n) := by
      ext i m
      exact congrArg Fin.val (congrFun (strictMono_fin_eq_id (emb_strictMono i)) m)
    subst hemb_eq
    rfl

lemma ne_indiscretePartition_props {n : ℕ} (hn : 1 ≤ n) {c : OrderedFinpartition n}
    (hne : c ≠ indiscretePartition n hn) :
    2 ≤ c.length ∧ ∀ i : Fin c.length, c.partSize i < n := by
  have hl_pos : 1 ≤ c.length := c.length_pos (by omega)
  have hl_ne1 : c.length ≠ 1 := fun h => hne (eq_indiscretePartition_of_length_eq_one hn c h)
  have hl_ge2 : 2 ≤ c.length := by omega
  refine ⟨hl_ge2, fun i => ?_⟩
  have hle : c.partSize i ≤ n := c.partSize_le i
  by_contra hnot
  have heq : c.partSize i = n := by omega
  have hsurj : Function.Surjective (c.emb i) := by
    have hinj := (c.emb_strictMono i).injective
    have hcard : Fintype.card (Fin (c.partSize i)) = Fintype.card (Fin n) := by simp [heq]
    exact (Fintype.bijective_iff_injective_and_card (c.emb i)).mpr ⟨hinj, hcard⟩ |>.2
  let j : Fin c.length := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    have hi_lt : i.val < c.length := i.isLt
    dsimp only [j] at hv
    split_ifs at hv with hi0 <;> (dsimp only at hv; omega)
  obtain ⟨a, ha⟩ := hsurj (c.emb j ⟨0, c.partSize_pos j⟩)
  exact Set.disjoint_left.mp (c.disjoint (Set.mem_univ i) (Set.mem_univ j) hji)
    ⟨a, ha⟩ ⟨⟨0, c.partSize_pos j⟩, rfl⟩

lemma compAlongOrderedFinpartition_indiscrete {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (f : E → F) (x : E) {n : ℕ} (hn : 1 ≤ n) :
    (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x)
        (indiscretePartition n hn) =
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) := by
  ext v
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, indiscretePartition, ftaylorSeries,
    iteratedFDeriv_one_apply]
  rfl

/-- Multidimensional Faà di Bruno top-term splitting: for `n ≥ 1` and `C^∞` `g, f`,
`iteratedFDeriv ℝ n (g ∘ f) x` equals `fderiv ℝ g (f x) ∘ iteratedFDeriv ℝ n f x`
plus the sum over all partitions `c ≠ indiscretePartition n hn` (each having `2 ≤ c.length`
and `c.partSize i < n` for all `i`). -/
lemma iteratedFDeriv_comp_split_top {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ ∞ g (f x)) (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} (hn : 1 ≤ n) :
    iteratedFDeriv ℝ n (g ∘ f) x =
      (fderiv ℝ g (f x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f x) +
      ∑ c ∈ Finset.univ.filter (fun c : OrderedFinpartition n => c ≠ indiscretePartition n hn),
        (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c := by
  classical
  rw [iteratedFDeriv_comp (n := ∞) hg hf (by simp)]
  unfold FormalMultilinearSeries.taylorComp
  have hmem : indiscretePartition n hn ∈ (Finset.univ : Finset (OrderedFinpartition n)) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem, compAlongOrderedFinpartition_indiscrete g f x hn]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c; simp [Finset.mem_erase]

/-- Smoothness of `iteratedFDeriv ℝ j f` on an open set `W`. -/
lemma contDiffOn_iteratedFDeriv_of_isOpen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {W : Set E} (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) :
    ∀ j : ℕ, ContDiffOn ℝ ∞ (iteratedFDeriv ℝ j f) W := by
  intro j
  induction j with
  | zero =>
    have heq : iteratedFDeriv ℝ 0 f = fun x =>
        (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap (f x) := by
      ext x v
      simp [iteratedFDeriv_zero_apply, ContinuousLinearEquiv.coe_coe]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  | succ j ihj =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (iteratedFDeriv ℝ j f)) W := ihj.fderiv_of_isOpen hW (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hfd

/-- Congruence of `iteratedFDeriv ℝ k` under local eventual equality. -/
lemma eventuallyEq_iteratedFDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (hev : f =ᶠ[𝓝 x] g) :
    ∀ k : ℕ, iteratedFDeriv ℝ k f x = iteratedFDeriv ℝ k g x := by
  intro k
  induction k generalizing x with
  | zero =>
    ext v
    simp [iteratedFDeriv_zero_apply, hev.eq_of_nhds]
  | succ k ihk =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      Function.comp_apply]
    congr 1
    have hev_k : iteratedFDeriv ℝ k f =ᶠ[𝓝 x] iteratedFDeriv ℝ k g := by
      filter_upwards [hev.eventually_nhds] with y hy
      exact ihk hy
    exact hev_k.fderiv_eq

/-- Helper: product of norms over `Fin m` bounded by `D ^ m`. -/
private lemma prod_norm_le_pow {ι : Type*} [Fintype ι] {f : ι → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h0 : ∀ i, 0 ≤ f i) (hbd : ∀ i, f i ≤ D) :
    (∏ i : ι, f i) ≤ D ^ Fintype.card ι := by
  classical
  have haux : ∀ s : Finset ι, (∏ i ∈ s, f i) ≤ D ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hbd a) ih (Finset.prod_nonneg fun i _ => h0 i) hD
  exact haux Finset.univ

/-- MVT Lipschitz bound for `iteratedFDeriv ℝ j g` on a convex open set `W`. -/
lemma norm_iteratedFDeriv_sub_le_of_convex {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {W : Set F} (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hg : ContDiffOn ℝ ∞ g W) {j : ℕ} {M : ℝ}
    (hbd : ∀ y ∈ W, ‖iteratedFDeriv ℝ (j + 1) g y‖ ≤ M)
    {y₁ y₂ : F} (hy₁ : y₁ ∈ W) (hy₂ : y₂ ∈ W) :
    ‖iteratedFDeriv ℝ j g y₁ - iteratedFDeriv ℝ j g y₂‖ ≤ M * ‖y₁ - y₂‖ := by
  have hdiff : ∀ y ∈ W, DifferentiableAt ℝ (iteratedFDeriv ℝ j g) y := fun y hy =>
    ((contDiffOn_iteratedFDeriv_of_isOpen hW_open hg j).contDiffAt (hW_open.mem_nhds hy)).differentiableAt (by simp)
  have hfbd : ∀ y ∈ W, ‖fderiv ℝ (iteratedFDeriv ℝ j g) y‖ ≤ M := fun y hy => by
    have h1 := hbd y hy
    rwa [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map] at h1
  exact hW_conv.norm_image_sub_le_of_norm_fderiv_le hdiff hfbd hy₂ hy₁

/-- Uniform bound on `‖iteratedFDeriv ℝ n (g ∘ f₁ - g ∘ f₀) x‖` using Mathlib's
`OrderedFinpartition.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le`. -/
lemma norm_iteratedFDeriv_comp_sub_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f₀ f₁ : E → F} {W : Set F} {x : E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hg : ContDiffOn ℝ ∞ g W)
    (hf₀ : ContDiffAt ℝ ∞ f₀ x) (hf₁ : ContDiffAt ℝ ∞ f₁ x)
    (hy₀ : f₀ x ∈ W) (hy₁ : f₁ x ∈ W)
    {n : ℕ} {M_g D Δ : ℝ} (hMg : 0 ≤ M_g) (hD : 1 ≤ D) (hΔ : 0 ≤ Δ)
    (hg_bd : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ y ∈ W, ‖iteratedFDeriv ℝ j g y‖ ≤ M_g)
    (hf_bd : ∀ l, 1 ≤ l → l ≤ n →
      ‖iteratedFDeriv ℝ l f₀ x‖ ≤ D ∧ ‖iteratedFDeriv ℝ l f₁ x‖ ≤ D)
    (hdiff_bd : ∀ l ≤ n, ‖iteratedFDeriv ℝ l (fun y => f₁ y - f₀ y) x‖ ≤ Δ) :
    ‖iteratedFDeriv ℝ n (fun y => g (f₁ y) - g (f₀ y)) x‖ ≤
      ((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1)) * M_g * D ^ n * Δ := by
  classical
  have hcomp₁ : ContDiffAt ℝ ∞ (g ∘ f₁) x := (hg.contDiffAt (hW_open.mem_nhds hy₁)).comp x hf₁
  have hcomp₀ : ContDiffAt ℝ ∞ (g ∘ f₀) x := (hg.contDiffAt (hW_open.mem_nhds hy₀)).comp x hf₀
  have hsub_eq : iteratedFDeriv ℝ n (fun y => g (f₁ y) - g (f₀ y)) x =
      iteratedFDeriv ℝ n (g ∘ f₁) x - iteratedFDeriv ℝ n (g ∘ f₀) x := by
    change iteratedFDeriv ℝ n ((g ∘ f₁) - (g ∘ f₀)) x = _
    exact iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (hcomp₁.of_le (by simp)) (hcomp₀.of_le (by simp))
  rw [hsub_eq]
  have hΔ0 : ‖f₁ x - f₀ x‖ ≤ Δ := by
    have := hdiff_bd 0 (Nat.zero_le n)
    rwa [norm_iteratedFDeriv_zero] at this
  cases n with
  | zero =>
    have h0 : ‖iteratedFDeriv ℝ 0 (g ∘ f₁) x - iteratedFDeriv ℝ 0 (g ∘ f₀) x‖ =
        ‖g (f₁ x) - g (f₀ x)‖ := by
      have heq : iteratedFDeriv ℝ 0 (g ∘ f₁) x - iteratedFDeriv ℝ 0 (g ∘ f₀) x =
          (continuousMultilinearCurryFin0 ℝ E G).symm (g (f₁ x) - g (f₀ x)) := by
        ext v; simp [iteratedFDeriv_zero_apply]
      rw [heq, LinearIsometryEquiv.norm_map]
    rw [h0]
    have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv hg (j := 0)
      (fun y hy => hg_bd 1 le_rfl le_rfl y hy) hy₁ hy₀
    have h0' : ‖iteratedFDeriv ℝ 0 g (f₁ x) - iteratedFDeriv ℝ 0 g (f₀ x)‖ =
        ‖g (f₁ x) - g (f₀ x)‖ := by
      have heq : iteratedFDeriv ℝ 0 g (f₁ x) - iteratedFDeriv ℝ 0 g (f₀ x) =
          (continuousMultilinearCurryFin0 ℝ F G).symm (g (f₁ x) - g (f₀ x)) := by
        ext v; simp [iteratedFDeriv_zero_apply]
      rw [heq, LinearIsometryEquiv.norm_map]
    rw [h0'] at hmvt
    have hcard : 1 ≤ (Fintype.card (OrderedFinpartition 0) : ℝ) := by
      have : Nonempty (OrderedFinpartition 0) := ⟨default⟩
      exact_mod_cast Fintype.card_pos (α := OrderedFinpartition 0)
    calc ‖g (f₁ x) - g (f₀ x)‖ ≤ M_g * ‖f₁ x - f₀ x‖ := hmvt
      _ ≤ M_g * Δ := mul_le_mul_of_nonneg_left hΔ0 hMg
      _ ≤ ((Fintype.card (OrderedFinpartition 0) : ℝ) * (((0 : ℕ) : ℝ) + 1)) * M_g * D ^ 0 * Δ := by
        have hpos : 0 ≤ M_g * Δ := mul_nonneg hMg hΔ
        have heq : ((Fintype.card (OrderedFinpartition 0) : ℝ) * (((0 : ℕ) : ℝ) + 1)) * M_g * D ^ 0 * Δ =
            (Fintype.card (OrderedFinpartition 0) : ℝ) * (M_g * Δ) := by simp
        rw [heq]
        exact le_mul_of_one_le_left hpos hcard
  | succ n =>
    set k := n + 1
    rw [iteratedFDeriv_comp (n := ∞) (hg.contDiffAt (hW_open.mem_nhds hy₁)) hf₁ (by simp),
      iteratedFDeriv_comp (n := ∞) (hg.contDiffAt (hW_open.mem_nhds hy₀)) hf₀ (by simp)]
    simp only [FormalMultilinearSeries.taylorComp, ← Finset.sum_sub_distrib]
    have hsum_le := norm_sum_le (Finset.univ : Finset (OrderedFinpartition k))
      (fun c => (ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
        (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c)
    refine hsum_le.trans ?_
    have hterm : ∀ c : OrderedFinpartition k,
        ‖(ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
          (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c‖ ≤
          ((k : ℝ) + 1) * M_g * D ^ k * Δ := by
      intro c
      have hlen_pos : 1 ≤ c.length := c.length_pos (Nat.succ_pos n)
      have hlen_le : c.length ≤ k := c.length_le
      have hbd := c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
        (ftaylorSeries ℝ g (f₁ x) c.length) (ftaylorSeries ℝ g (f₀ x) c.length)
        (fun i => ftaylorSeries ℝ f₁ x (c.partSize i))
        (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))
      have h1 : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ ≤ M_g :=
        hg_bd c.length hlen_pos (by omega) (f₁ x) hy₁
      have h2 : ‖ftaylorSeries ℝ g (f₁ x) c.length - ftaylorSeries ℝ g (f₀ x) c.length‖ ≤ M_g * Δ := by
        have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv hg (j := c.length)
          (fun y hy => hg_bd (c.length + 1) (by omega) (by omega) y hy) hy₁ hy₀
        exact hmvt.trans (mul_le_mul_of_nonneg_left hΔ0 hMg)
      have h3 : max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
          ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ≤ D := by
        refine max_le ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; exact (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).2
        · rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; exact (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).1
      have h4 : ‖(fun i => ftaylorSeries ℝ f₁ x (c.partSize i)) -
          (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))‖ ≤ Δ := by
        rw [pi_norm_le_iff_of_nonneg hΔ]
        intro i
        change ‖iteratedFDeriv ℝ (c.partSize i) f₁ x - iteratedFDeriv ℝ (c.partSize i) f₀ x‖ ≤ Δ
        have hsub_i := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := c.partSize i)
          (hf₁.of_le (by simp)) (hf₀.of_le (by simp))
        rw [← hsub_i]
        exact hdiff_bd (c.partSize i) (c.partSize_le i)
      have h5 : (∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖) ≤ D ^ k := by
        calc ∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖
            ≤ D ^ Fintype.card (Fin c.length) :=
              prod_norm_le_pow (by linarith) (fun _ => norm_nonneg _)
                (fun i => (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).1)
          _ = D ^ c.length := by simp
          _ ≤ D ^ k := pow_le_pow_right₀ hD hlen_le
      have hpow1 : max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
            ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) ≤ D ^ k := by
        calc _ ≤ D ^ (c.length - 1) := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) h3 _
          _ ≤ D ^ k := pow_le_pow_right₀ hD (by omega)
      have hlen_real : (c.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlen_le
      have hterm1 : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) *
          max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
            ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) *
          ‖(fun i => ftaylorSeries ℝ f₁ x (c.partSize i)) -
            (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))‖ ≤ (k : ℝ) * M_g * D ^ k * Δ := by
        have ha : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) ≤ M_g * (k : ℝ) :=
          mul_le_mul h1 hlen_real (Nat.cast_nonneg _) hMg
        have hb : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) *
            max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
              ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) ≤ M_g * (k : ℝ) * D ^ k :=
          mul_le_mul ha hpow1 (by positivity) (by positivity)
        have hc := mul_le_mul hb h4 (norm_nonneg _) (by positivity)
        linarith only [hc]
      have hterm2 : ‖ftaylorSeries ℝ g (f₁ x) c.length - ftaylorSeries ℝ g (f₀ x) c.length‖ *
          (∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖) ≤ M_g * D ^ k * Δ := by
        have ha := mul_le_mul h2 h5 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hMg hΔ)
        linarith only [ha]
      have hsum_eq : (k : ℝ) * M_g * D ^ k * Δ + M_g * D ^ k * Δ = ((k : ℝ) + 1) * M_g * D ^ k * Δ := by ring
      exact hbd.trans (by linarith only [hterm1, hterm2, hsum_eq])
    calc ∑ c : OrderedFinpartition k,
          ‖(ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
            (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c‖
        ≤ ∑ _c : OrderedFinpartition k, ((k : ℝ) + 1) * M_g * D ^ k * Δ :=
          Finset.sum_le_sum fun c _ => hterm c
      _ = ((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * M_g * D ^ k * Δ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Split version of `norm_iteratedFDeriv_comp_sub_comp_le` for `n ≥ 1`:
separates out the linear top-order term `(fderiv ℝ g (f₁ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n (f₁ - f₀) x)`
so the remaining error ONLY depends on `‖iteratedFDeriv ℝ l (f₁ - f₀) x‖` for `0 ≤ l < n`! -/
lemma norm_iteratedFDeriv_comp_sub_comp_split_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f₀ f₁ : E → F} {W : Set F} {x : E}
    (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hg : ContDiffOn ℝ ∞ g W)
    (hf₀ : ContDiffAt ℝ ∞ f₀ x) (hf₁ : ContDiffAt ℝ ∞ f₁ x)
    (hy₀ : f₀ x ∈ W) (hy₁ : f₁ x ∈ W)
    {n : ℕ} (hn : 1 ≤ n) {M_g D Δ_prev : ℝ} (hMg : 0 ≤ M_g) (hD : 1 ≤ D) (hΔ : 0 ≤ Δ_prev)
    (hg_bd : ∀ j, 1 ≤ j → j ≤ n + 1 → ∀ y ∈ W, ‖iteratedFDeriv ℝ j g y‖ ≤ M_g)
    (hf_bd : ∀ l, 1 ≤ l → l ≤ n →
      ‖iteratedFDeriv ℝ l f₀ x‖ ≤ D ∧ ‖iteratedFDeriv ℝ l f₁ x‖ ≤ D)
    (hdiff_bd : ∀ l < n, ‖iteratedFDeriv ℝ l (fun y => f₁ y - f₀ y) x‖ ≤ Δ_prev) :
    ‖iteratedFDeriv ℝ n (fun y => g (f₁ y) - g (f₀ y)) x -
        (fderiv ℝ g (f₁ x)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fun y => f₁ y - f₀ y) x)‖ ≤
      (((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1) + 1) * M_g * D ^ n) * Δ_prev := by
  classical
  have hcomp₁ : ContDiffAt ℝ ∞ (g ∘ f₁) x := (hg.contDiffAt (hW_open.mem_nhds hy₁)).comp x hf₁
  have hcomp₀ : ContDiffAt ℝ ∞ (g ∘ f₀) x := (hg.contDiffAt (hW_open.mem_nhds hy₀)).comp x hf₀
  have hsub_eq : iteratedFDeriv ℝ n (fun y => g (f₁ y) - g (f₀ y)) x =
      iteratedFDeriv ℝ n (g ∘ f₁) x - iteratedFDeriv ℝ n (g ∘ f₀) x := by
    change iteratedFDeriv ℝ n ((g ∘ f₁) - (g ∘ f₀)) x = _
    exact iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (hcomp₁.of_le (by simp)) (hcomp₀.of_le (by simp))
  have hf_sub : iteratedFDeriv ℝ n (fun y => f₁ y - f₀ y) x =
      iteratedFDeriv ℝ n f₁ x - iteratedFDeriv ℝ n f₀ x := by
    change iteratedFDeriv ℝ n (f₁ - f₀) x = _
    exact iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := n) (hf₁.of_le (by simp)) (hf₀.of_le (by simp))
  rw [hsub_eq, hf_sub,
    iteratedFDeriv_comp_split_top (hg.contDiffAt (hW_open.mem_nhds hy₁)) hf₁ hn,
    iteratedFDeriv_comp_split_top (hg.contDiffAt (hW_open.mem_nhds hy₀)) hf₀ hn]
  set S_rem : Finset (OrderedFinpartition n) :=
    Finset.univ.filter (fun c => c ≠ indiscretePartition n hn)
  have hlin_split :
      (fderiv ℝ g (f₁ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f₁ x) +
        (∑ c ∈ S_rem, (ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c) -
      ((fderiv ℝ g (f₀ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f₀ x) +
        (∑ c ∈ S_rem, (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c)) -
      (fderiv ℝ g (f₁ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f₁ x - iteratedFDeriv ℝ n f₀ x) =
      (fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f₀ x) +
      ∑ c ∈ S_rem,
        ((ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
          (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c) := by
    ext v
    simp [Finset.sum_sub_distrib]
    abel
  rw [hlin_split]
  have hΔ0 : ‖f₁ x - f₀ x‖ ≤ Δ_prev := by
    have := hdiff_bd 0 (by omega)
    rwa [norm_iteratedFDeriv_zero] at this
  have hlead_err : ‖(fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)).compContinuousMultilinearMap
      (iteratedFDeriv ℝ n f₀ x)‖ ≤ M_g * D ^ n * Δ_prev := by
    have hfd_sub : ‖fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)‖ ≤ M_g * Δ_prev := by
      have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv hg (j := 1)
        (fun y hy => hg_bd 2 (by omega) (by omega) y hy) hy₁ hy₀
      have h1_eq : ‖iteratedFDeriv ℝ 1 g (f₁ x) - iteratedFDeriv ℝ 1 g (f₀ x)‖ =
          ‖fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)‖ := by
        have heq : iteratedFDeriv ℝ 1 g (f₁ x) - iteratedFDeriv ℝ 1 g (f₀ x) =
            (continuousMultilinearCurryFin1 ℝ F G).symm (fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)) := by
          ext v; simp [iteratedFDeriv_one_apply]
        rw [heq, LinearIsometryEquiv.norm_map]
      rw [h1_eq] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hΔ0 hMg)
    have hf0_n : ‖iteratedFDeriv ℝ n f₀ x‖ ≤ D ^ n :=
      (hf_bd n hn le_rfl).1.trans (le_self_pow₀ hD (by omega))
    calc ‖(fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ n f₀ x)‖
        ≤ ‖fderiv ℝ g (f₁ x) - fderiv ℝ g (f₀ x)‖ * ‖iteratedFDeriv ℝ n f₀ x‖ :=
          ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
      _ ≤ (M_g * Δ_prev) * D ^ n := mul_le_mul hfd_sub hf0_n (norm_nonneg _) (mul_nonneg hMg hΔ)
      _ = M_g * D ^ n * Δ_prev := by ring
  have hrem_err : ‖∑ c ∈ S_rem,
        ((ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
          (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c)‖ ≤
      ((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1)) * M_g * D ^ n * Δ_prev := by
    refine (norm_sum_le S_rem _).trans ?_
    have hterm : ∀ c ∈ S_rem,
        ‖(ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
          (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c‖ ≤
          ((n : ℝ) + 1) * M_g * D ^ n * Δ_prev := by
      intro c hc
      have hne : c ≠ indiscretePartition n hn := (Finset.mem_filter.mp hc).2
      have ⟨hlen_ge2, hps_lt⟩ := ne_indiscretePartition_props hn hne
      have hlen_le : c.length ≤ n := c.length_le
      have hbd := c.norm_compAlongOrderedFinpartition_sub_compAlongOrderedFinpartition_le
        (ftaylorSeries ℝ g (f₁ x) c.length) (ftaylorSeries ℝ g (f₀ x) c.length)
        (fun i => ftaylorSeries ℝ f₁ x (c.partSize i))
        (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))
      have h1 : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ ≤ M_g :=
        hg_bd c.length (by omega) (by omega) (f₁ x) hy₁
      have h2 : ‖ftaylorSeries ℝ g (f₁ x) c.length - ftaylorSeries ℝ g (f₀ x) c.length‖ ≤ M_g * Δ_prev := by
        have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv hg (j := c.length)
          (fun y hy => hg_bd (c.length + 1) (by omega) (by omega) y hy) hy₁ hy₀
        exact hmvt.trans (mul_le_mul_of_nonneg_left hΔ0 hMg)
      have h3 : max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
          ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ≤ D := by
        refine max_le ?_ ?_
        · rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; exact (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).2
        · rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; exact (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).1
      have h4 : ‖(fun i => ftaylorSeries ℝ f₁ x (c.partSize i)) -
          (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))‖ ≤ Δ_prev := by
        rw [pi_norm_le_iff_of_nonneg hΔ]
        intro i
        change ‖iteratedFDeriv ℝ (c.partSize i) f₁ x - iteratedFDeriv ℝ (c.partSize i) f₀ x‖ ≤ Δ_prev
        have hsub_i := iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := c.partSize i)
          (hf₁.of_le (by simp)) (hf₀.of_le (by simp))
        rw [← hsub_i]
        exact hdiff_bd (c.partSize i) (hps_lt i)
      have h5 : (∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖) ≤ D ^ n := by
        calc ∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖
            ≤ D ^ Fintype.card (Fin c.length) :=
              prod_norm_le_pow (by linarith) (fun _ => norm_nonneg _)
                (fun i => (hf_bd (c.partSize i) (c.partSize_pos i) (c.partSize_le i)).1)
          _ = D ^ c.length := by simp
          _ ≤ D ^ n := pow_le_pow_right₀ hD hlen_le
      have hpow1 : max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
            ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) ≤ D ^ n := by
        calc _ ≤ D ^ (c.length - 1) := pow_le_pow_left₀ (le_trans (norm_nonneg _) (le_max_left _ _)) h3 _
          _ ≤ D ^ n := pow_le_pow_right₀ hD (by omega)
      have hlen_real : (c.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hlen_le
      have hterm1 : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) *
          max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
            ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) *
          ‖(fun i => ftaylorSeries ℝ f₁ x (c.partSize i)) -
            (fun i => ftaylorSeries ℝ f₀ x (c.partSize i))‖ ≤ (n : ℝ) * M_g * D ^ n * Δ_prev := by
        have ha : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) ≤ M_g * (n : ℝ) :=
          mul_le_mul h1 hlen_real (Nat.cast_nonneg _) hMg
        have hb : ‖ftaylorSeries ℝ g (f₁ x) c.length‖ * (c.length : ℝ) *
            max ‖fun i => ftaylorSeries ℝ f₁ x (c.partSize i)‖
              ‖fun i => ftaylorSeries ℝ f₀ x (c.partSize i)‖ ^ (c.length - 1) ≤ M_g * (n : ℝ) * D ^ n :=
          mul_le_mul ha hpow1 (by positivity) (by positivity)
        have hc' := mul_le_mul hb h4 (norm_nonneg _) (by positivity)
        linarith only [hc']
      have hterm2 : ‖ftaylorSeries ℝ g (f₁ x) c.length - ftaylorSeries ℝ g (f₀ x) c.length‖ *
          (∏ i : Fin c.length, ‖ftaylorSeries ℝ f₀ x (c.partSize i)‖) ≤ M_g * D ^ n * Δ_prev := by
        have ha := mul_le_mul h2 h5 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hMg hΔ)
        linarith only [ha]
      have hsum_eq : (n : ℝ) * M_g * D ^ n * Δ_prev + M_g * D ^ n * Δ_prev =
          ((n : ℝ) + 1) * M_g * D ^ n * Δ_prev := by ring
      exact hbd.trans (by linarith only [hterm1, hterm2, hsum_eq])
    calc ∑ c ∈ S_rem,
          ‖(ftaylorSeries ℝ g (f₁ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₁ x) c -
            (ftaylorSeries ℝ g (f₀ x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f₀ x) c‖
        ≤ ∑ _c ∈ S_rem, ((n : ℝ) + 1) * M_g * D ^ n * Δ_prev := Finset.sum_le_sum hterm
      _ = (S_rem.card : ℝ) * (((n : ℝ) + 1) * M_g * D ^ n * Δ_prev) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card (OrderedFinpartition n) : ℝ) * (((n : ℝ) + 1) * M_g * D ^ n * Δ_prev) := by
          have hcard : (S_rem.card : ℝ) ≤ (Fintype.card (OrderedFinpartition n) : ℝ) := by
            exact_mod_cast Finset.card_le_univ S_rem
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1)) * M_g * D ^ n * Δ_prev := by ring
  refine (norm_add_le _ _).trans ?_
  have heq : M_g * D ^ n * Δ_prev +
      ((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1)) * M_g * D ^ n * Δ_prev =
      (((Fintype.card (OrderedFinpartition n) : ℝ) * ((n : ℝ) + 1) + 1) * M_g * D ^ n) * Δ_prev := by ring
  linarith only [hlead_err, hrem_err, heq]

/-- 2D bridge: `iterPDeriv p q φ (u, s)` equals `iteratedFDeriv ℝ (p + q) φ (u, s)` evaluated on
`p` copies of `(1, 0)` followed by `q` copies of `(0, 1)`. -/
lemma iterPDeriv_eq_iteratedFDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ∀ p q : ℕ, ∀ r ∈ U,
      iterPDeriv p q φ r =
        iteratedFDeriv ℝ (p + q) φ r (fun i => if i.val < p then (1, 0) else (0, 1)) := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero =>
      intro r _
      simp [iterPDeriv, iterPDerivS, iteratedFDeriv_zero_apply]
    | succ q ihq =>
      intro r hr
      rw [iterPDeriv_zero_succ]
      have hψ_cd := contDiffOn_iterPDeriv hU hφ 0 q
      have hdiff := (hψ_cd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
      rw [pderivS_eq_fderiv hdiff]
      have hev : iterPDeriv 0 q φ =ᶠ[𝓝 r]
          fun x => iteratedFDeriv ℝ q φ x (fun _ => ((0 : ℝ), (1 : ℝ))) := by
        filter_upwards [hU.mem_nhds hr] with x hx
        have h1 := ihq x hx
        rw [zero_add] at h1
        simpa only [Nat.not_lt_zero, ↓reduceIte] using h1
      rw [hev.fderiv_eq]
      have hfd_cd := contDiffOn_iteratedFDeriv_of_isOpen hU hφ q
      have hfd_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ q φ) r :=
        (hfd_cd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
      have hclm : HasFDerivAt (fun x => iteratedFDeriv ℝ q φ x (fun _ => ((0 : ℝ), (1 : ℝ))))
          ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => ℝ × ℝ) ℝ (fun _ => (0, 1))).comp
            (fderiv ℝ (iteratedFDeriv ℝ q φ) r)) r :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin q => ℝ × ℝ) ℝ (fun _ => (0, 1))).hasFDerivAt.comp r
          hfd_diff.hasFDerivAt
      rw [hclm.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
        zero_add, iteratedFDeriv_succ_apply_left]
      rfl
  | succ p ihp =>
    intro q r hr
    rw [iterPDeriv_succ_left]
    have hψ_cd := contDiffOn_iterPDeriv hU hφ p q
    have hdiff := (hψ_cd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
    rw [pderivU_eq_fderiv hdiff]
    let v : Fin (p + q) → ℝ × ℝ := fun i => if i.val < p then (1, 0) else (0, 1)
    have hev : iterPDeriv p q φ =ᶠ[𝓝 r] fun x => iteratedFDeriv ℝ (p + q) φ x v := by
      filter_upwards [hU.mem_nhds hr] with x hx
      exact ihp q x hx
    rw [hev.fderiv_eq]
    have hfd_cd := contDiffOn_iteratedFDeriv_of_isOpen hU hφ (p + q)
    have hfd_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (p + q) φ) r :=
      (hfd_cd.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
    have hclm : HasFDerivAt (fun x => iteratedFDeriv ℝ (p + q) φ x v)
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + q) => ℝ × ℝ) ℝ v).comp
          (fderiv ℝ (iteratedFDeriv ℝ (p + q) φ) r)) r :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (p + q) => ℝ × ℝ) ℝ v).hasFDerivAt.comp r
        hfd_diff.hasFDerivAt
    rw [hclm.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply]
    have hadd : p + 1 + q = (p + q) + 1 := by omega
    have hsucc : iteratedFDeriv ℝ (p + 1 + q) φ r (fun i => if i.val < p + 1 then (1, 0) else (0, 1)) =
        fderiv ℝ (iteratedFDeriv ℝ (p + q) φ) r (1, 0) v := by
      have hcast : ∀ (m : ℕ) (hm : m = (p + q) + 1),
          iteratedFDeriv ℝ m φ r (fun i => if i.val < p + 1 then (1, 0) else (0, 1)) =
          iteratedFDeriv ℝ ((p + q) + 1) φ r (fun i => if i.val < p + 1 then (1, 0) else (0, 1)) := by
        intro m hm; subst hm; rfl
      rw [hcast (p + 1 + q) hadd, iteratedFDeriv_succ_apply_left]
      have h0 : (if (0 : Fin (p + q + 1)).val < p + 1 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) = (1, 0) := by
        simp
      rw [h0]
      congr 1
      funext i
      dsimp only [v, Fin.tail]
      simp
    exact hsucc.symm

lemma abs_iterPDeriv_le_norm_iteratedFDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (p q : ℕ) {r : ℝ × ℝ} (hr : r ∈ U) :
    |iterPDeriv p q φ r| ≤ ‖iteratedFDeriv ℝ (p + q) φ r‖ := by
  rw [iterPDeriv_eq_iteratedFDeriv hU hφ p q r hr, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hprod : (∏ i : Fin (p + q), ‖if i.val < p then ((1 : ℝ), (0 : ℝ)) else ((0 : ℝ), (1 : ℝ))‖) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs <;> simp
  rw [hprod, mul_one]

/-! ### 2. Commuting `d/dt` with `iteratedFDeriv`, smooth forward-flow gluing, and `C^K` flow bounds -/

/-- Joint `C^∞` regularity of `p ↦ iteratedFDeriv ℝ k (Ψ p.1) p.2`. -/
lemma contDiffOn_iteratedFDeriv_param {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    {Ψ : ℝ → E → F} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (I ×ˢ U)) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (fun p : ℝ × E => iteratedFDeriv ℝ k (Ψ p.1) p.2) (I ×ˢ U) := by
  intro k
  induction k with
  | zero =>
    have heq : (fun p : ℝ × E => iteratedFDeriv ℝ 0 (Ψ p.1) p.2) =
        fun p => (continuousMultilinearCurryFin0 ℝ E F).symm (Function.uncurry Ψ p) := by
      ext ⟨t, x⟩ v; simp [iteratedFDeriv_zero_apply]
    rw [heq]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hΨ
  | succ k ihk =>
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fun p : ℝ × E => iteratedFDeriv ℝ k (Ψ p.1) p.2)) (I ×ˢ U) :=
      ihk.fderiv_of_isOpen (hI.prod hU) (by simp)
    let L_inr : (ℝ × E →L[ℝ] (E [×k]→L[ℝ] F)) →L[ℝ] (E →L[ℝ] (E [×k]→L[ℝ] F)) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) (E [×k]→L[ℝ] F)).flip (ContinuousLinearMap.inr ℝ ℝ E)
    let L_curry : (E →L[ℝ] (E [×k]→L[ℝ] F)) →L[ℝ] (E [×(k + 1)]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp_cd : ContDiffOn ℝ ∞
        ((L_curry.comp L_inr) ∘ fderiv ℝ (fun q : ℝ × E => iteratedFDeriv ℝ k (Ψ q.1) q.2)) (I ×ˢ U) :=
      (L_curry.comp L_inr).contDiff.comp_contDiffOn hfd_cd
    refine hcomp_cd.congr fun p hp => ?_
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, L_curry, L_inr,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    congr 1
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × E => iteratedFDeriv ℝ k (Ψ q.1) q.2) p :=
      (ihk.contDiffAt ((hI.prod hU).mem_nhds hp)).differentiableAt (by simp)
    have hslice : HasFDerivAt (fun y => iteratedFDeriv ℝ k (Ψ p.1) y)
        ((fderiv ℝ (fun q : ℝ × E => iteratedFDeriv ℝ k (Ψ q.1) q.2) p).comp
          (ContinuousLinearMap.inr ℝ ℝ E)) p.2 := by
      have h1 : HasFDerivAt (fun y : E => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
        (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
      exact hdiff.hasFDerivAt.comp p.2 h1
    exact hslice.fderiv

/-- One-step Schwarz commutation between `d/dt` and spatial `fderiv` on `I ×ˢ U`
(stated with `HasFDerivAt` so the normed-space `AddCommGroup` instance on `E →L[ℝ] G` is preserved). -/
private lemma hasFDerivAt_fderiv_param {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    {g : ℝ → E → G} (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (I ×ˢ U))
    {t : ℝ} (ht : t ∈ I) {x : E} (hx : x ∈ U) :
    HasFDerivAt (fun τ => fderiv ℝ (g τ) x)
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fderiv ℝ (fun y => deriv (fun τ => g τ y) t) x)) t := by
  have hp : (t, x) ∈ I ×ˢ U := ⟨ht, hx⟩
  have hIU : IsOpen (I ×ˢ U) := hI.prod hU
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry g)) (I ×ˢ U) :=
    hg.fderiv_of_isOpen hIU (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry g)) (t, x) :=
    (hfd_cd.contDiffAt (hIU.mem_nhds hp)).differentiableAt (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry g) (t, x) :=
    ((hg.contDiffAt (hIU.mem_nhds hp)).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  let L_inr : (ℝ × E →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) G).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have hev_t : (fun τ => fderiv ℝ (g τ) x) =ᶠ[𝓝 t]
      fun τ => L_inr (fderiv ℝ (Function.uncurry g) (τ, x)) := by
    filter_upwards [hI.mem_nhds ht] with τ hτ
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (τ, x) :=
      (hg.contDiffAt (hIU.mem_nhds ⟨hτ, hx⟩)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun y : E => (τ, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const τ x).prodMk (hasFDerivAt_id x)
    exact (hdiff.hasFDerivAt.comp x h1).fderiv
  have hd_lhs : HasFDerivAt (fun τ => L_inr (fderiv ℝ (Function.uncurry g) (τ, x)))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (L_inr (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x) (1, 0)))) t := by
    have h1 : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have h2 : HasDerivAt (fun τ => fderiv ℝ (Function.uncurry g) (τ, x))
        (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x) (1, 0)) t :=
      hfd_diff.hasFDerivAt.comp_hasDerivAt t h1
    exact (L_inr.hasFDerivAt.comp_hasDerivAt t h2).hasFDerivAt
  have hev_x : (fun y => deriv (fun τ => g τ y) t) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (Function.uncurry g) (t, y) ((1 : ℝ), (0 : E)) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) (t, y) :=
      (hg.contDiffAt (hIU.mem_nhds ⟨ht, hy⟩)).differentiableAt (by simp)
    have h1 : HasDerivAt (fun τ : ℝ => (τ, y)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have hd_rhs : HasFDerivAt (fun y => fderiv ℝ (Function.uncurry g) (t, y) ((1 : ℝ), (0 : E)))
      (((fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x)).flip ((1 : ℝ), (0 : E))).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) x := by
    have h1 : HasFDerivAt (fun y : E => (t, y)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have h2 : HasFDerivAt (fun q : ℝ × E => fderiv ℝ (Function.uncurry g) q ((1 : ℝ), (0 : E)))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x)).flip ((1 : ℝ), (0 : E))) (t, x) := by
      have ha := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t, x))
      have heq : fderiv ℝ (Function.uncurry g) (t, x) ∘L (0 : ℝ × E →L[ℝ] ℝ × E) +
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x)).flip ((1 : ℝ), (0 : E)) =
          (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x)).flip ((1 : ℝ), (0 : E)) := by
        apply ContinuousLinearMap.ext; intro q; simp
      rwa [heq] at ha
    exact h2.comp x h1
  have hfderiv_eq : fderiv ℝ (fun y => deriv (fun τ => g τ y) t) x =
      L_inr (fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, x) ((1 : ℝ), (0 : E))) := by
    rw [hev_x.fderiv_eq, hd_rhs.fderiv]
    ext v
    simp only [L_inr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply]
    exact (hsymm.eq ((1 : ℝ), (0 : E)) ((0 : ℝ), v)).symm
  rw [hfderiv_eq]
  exact hd_lhs.congr_of_eventuallyEq hev_t

/-- Commuting `d/dt` with `iteratedFDeriv ℝ k` for any jointly `C^∞` map `Ψ : ℝ → E → F`. -/
lemma hasDerivAt_iteratedFDeriv_param {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I : Set ℝ} {U : Set E} (hI : IsOpen I) (hU : IsOpen U)
    {Ψ : ℝ → E → F} (hΨ : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (I ×ˢ U)) :
    ∀ k : ℕ, ∀ t ∈ I, ∀ x ∈ U,
      HasDerivAt (fun τ => iteratedFDeriv ℝ k (Ψ τ) x)
        (iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t) x) t := by
  intro k
  induction k with
  | zero =>
    intro t ht x hx
    have hdiff : DifferentiableAt ℝ (Function.uncurry Ψ) (t, x) :=
      (hΨ.contDiffAt ((hI.prod hU).mem_nhds ⟨ht, hx⟩)).differentiableAt (by simp)
    have hd0 : HasDerivAt (fun τ => Ψ τ x) (deriv (fun τ => Ψ τ x) t) t := by
      have h1 : HasDerivAt (fun τ : ℝ => (τ, x)) ((1 : ℝ), (0 : E)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have h2 : HasDerivAt (fun τ => Ψ τ x) (fderiv ℝ (Function.uncurry Ψ) (t, x) ((1 : ℝ), (0 : E))) t := by
        simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt t h1
      rwa [← h2.deriv] at h2
    let L0 : F →L[ℝ] (E [×0]→L[ℝ] F) :=
      (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hclm : HasDerivAt (fun τ => L0 (Ψ τ x)) (L0 (deriv (fun τ => Ψ τ x) t)) t := by
      simpa [Function.comp_def] using L0.hasFDerivAt.comp_hasDerivAt t hd0
    have heq1 : (fun τ => L0 (Ψ τ x)) = fun τ => iteratedFDeriv ℝ 0 (Ψ τ) x := by
      ext τ v; simp [L0, iteratedFDeriv_zero_apply, ContinuousLinearEquiv.coe_coe]
    have heq2 : L0 (deriv (fun τ => Ψ τ x) t) =
        iteratedFDeriv ℝ 0 (fun y => deriv (fun τ => Ψ τ y) t) x := by
      ext v; simp [L0, iteratedFDeriv_zero_apply, ContinuousLinearEquiv.coe_coe]
    rwa [heq1, heq2] at hclm
  | succ k ihk =>
    intro t ht x hx
    let g : ℝ → E → (E [×k]→L[ℝ] F) := fun τ y => iteratedFDeriv ℝ k (Ψ τ) y
    have hg_cd : ContDiffOn ℝ ∞ (Function.uncurry g) (I ×ˢ U) :=
      contDiffOn_iteratedFDeriv_param hI hU hΨ k
    have hfd_d := hasFDerivAt_fderiv_param hI hU hg_cd ht hx
    have hev_y : (fun y => deriv (fun τ => g τ y) t) =ᶠ[𝓝 x]
        iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (ihk t ht y hy).deriv
    rw [hev_y.fderiv_eq] at hfd_d
    let L_curry : (E →L[ℝ] (E [×k]→L[ℝ] F)) →L[ℝ] (E [×(k + 1)]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hcomp_fd := L_curry.hasFDerivAt.comp t hfd_d
    have hclm : HasDerivAt (fun τ => L_curry (fderiv ℝ (g τ) x))
        (L_curry (fderiv ℝ (iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t)) x)) t := by
      have hsmul : L_curry.comp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (fderiv ℝ (iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t)) x)) =
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (L_curry (fderiv ℝ (iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t)) x)) := by
        ext; simp
      rw [hsmul] at hcomp_fd
      simpa [Function.comp_def] using hcomp_fd.hasDerivAt
    have heq1 : (fun τ => L_curry (fderiv ℝ (g τ) x)) = fun τ => iteratedFDeriv ℝ (k + 1) (Ψ τ) x := by
      funext τ
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]; rfl
    have heq2 : L_curry (fderiv ℝ (iteratedFDeriv ℝ k (fun y => deriv (fun τ => Ψ τ y) t)) x) =
        iteratedFDeriv ℝ (k + 1) (fun y => deriv (fun τ => Ψ τ y) t) x := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]; rfl
    rwa [heq1, heq2] at hclm

/-- **Smooth Forward-Flow Gluing (`exists_forward_flow_smooth`):**
Given a `C^∞` autonomous vector field `V` on an open set `W ⊆ E`, `T > 0`, a compact box
`K_box ⊆ W`, and an open set `U_init ⊆ K_box` such that any forward trajectory starting in
`U_init` on `[0, t₁]` (`t₁ ≤ T`) stays inside `K_box`, there exist `τ' > 0` and a jointly `C^∞`
flow `Φ : ℝ → E → E` on `Ioo (-τ') (T + τ') ×ˢ U_init` solving `Φ' = V(Φ)` with `Φ 0 = id`. -/
theorem exists_forward_flow_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} {W K_box U_init : Set E}
    (hW : IsOpen W) (hV : ContDiffOn ℝ ∞ V W)
    (hK_comp : IsCompact K_box) (hK_sub : K_box ⊆ W)
    (hU_open : IsOpen U_init) (hU_sub : U_init ⊆ K_box)
    {T : ℝ} (hT : 0 < T)
    (hstay : ∀ x ∈ U_init, ∀ t₁ ∈ Icc 0 T, ∀ γ : ℝ → E,
      γ 0 = x → (∀ t ∈ Icc 0 t₁, γ t ∈ W ∧ HasDerivAt γ (V (γ t)) t) → γ t₁ ∈ K_box) :
    ∃ τ' > (0 : ℝ), ∃ Φ : ℝ → E → E,
      (∀ x ∈ U_init, Φ 0 x = x) ∧
      (∀ x ∈ U_init, ∀ t ∈ Icc (-τ') (T + τ'), Φ t x ∈ W ∧ HasDerivAt (fun s => Φ s x) (V (Φ t x)) t) ∧
      ContDiffOn ℝ ∞ (Function.uncurry Φ) (Ioo (-τ') (T + τ') ×ˢ U_init) := by
  have hV1 : ContDiffOn ℝ 1 V W := hV.of_le (by simp)
  obtain ⟨r, hr, τ, hτ, hshort⟩ := exists_uniform_short_flow hW hV1 hK_comp hK_sub
  obtain ⟨U_box, Φ_s, hU_box_open, hK_U_box, hU_box_W, hΦ_s0, hΦ_s_ode⟩ :=
    exists_flow_on_compact hW hV1 hK_comp hK_sub hτ.le
      (fun p hp => hshort p hp p (mem_closedBall_self hr.le))
  have hΦ_s_cd : ContDiffOn ℝ ∞ (Function.uncurry Φ_s) (Ioo (-τ) τ ×ˢ U_box) :=
    contDiffOn_flow_uncurry hW hU_box_open hV hτ.le hΦ_s0 hΦ_s_ode
  -- Choose M ≥ 1 so step h := T / M ≤ τ / 3!
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * T / τ)
  let M : ℕ := max N 1
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let h : ℝ := T / (M : ℝ)
  have hh_pos : 0 < h := div_pos hT hM_real
  have hh_le : h ≤ τ / 3 := by
    have h1 : 3 * T / τ < (M : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have h2 : 3 * T < (M : ℝ) * τ := (div_lt_iff₀ hτ).mp h1
    rw [div_le_iff₀ hM_real]; linarith
  have hMh : (M : ℝ) * h = T := mul_div_cancel₀ T (ne_of_gt hM_real)
  -- Short-time semigroup law for Φ_s whenever |t₁| + |t₂| ≤ τ!
  have hsemi : ∀ q ∈ U_box, ∀ t₁ t₂ : ℝ,
      |t₁| + |t₂| ≤ τ → Φ_s t₁ q ∈ U_box →
      Φ_s (t₁ + t₂) q = Φ_s t₂ (Φ_s t₁ q) := by
    intro q hq t₁ t₂ hsum hq1
    have hmem1 : ∀ σ ∈ Icc (-|t₂|) |t₂|, t₁ + σ ∈ Icc (-τ) τ := fun σ hσ => by
      have hσ_abs : |σ| ≤ |t₂| := abs_le.mpr hσ
      exact abs_le.mp (le_trans (abs_add_le t₁ σ) (by linarith))
    have hmem2 : ∀ σ ∈ Icc (-|t₂|) |t₂|, σ ∈ Icc (-τ) τ := fun σ hσ => by
      have hσ_abs : |σ| ≤ |t₂| := abs_le.mpr hσ
      exact abs_le.mp (le_trans hσ_abs (by linarith [abs_nonneg t₁]))
    have huniq := ode_unique_Icc hW hV1 (abs_nonneg t₂)
      (γ₁ := fun σ => Φ_s (t₁ + σ) q) (γ₂ := fun σ => Φ_s σ (Φ_s t₁ q))
      (fun σ hσ => (hΦ_s_ode q hq (t₁ + σ) (hmem1 σ hσ)).1)
      (fun σ hσ => (hΦ_s_ode (Φ_s t₁ q) hq1 σ (hmem2 σ hσ)).1)
      (fun σ hσ => by
        have hd := (hΦ_s_ode q hq (t₁ + σ) (hmem1 σ hσ)).2.scomp σ ((hasDerivAt_id σ).const_add t₁)
        simpa [Function.comp_def] using hd)
      (fun σ hσ => (hΦ_s_ode (Φ_s t₁ q) hq1 σ (hmem2 σ hσ)).2)
      (by rw [add_zero, hΦ_s0 _ hq1])
    exact huniq t₂ ⟨neg_abs_le t₂, le_abs_self t₂⟩
  -- Iterated step map S_step m := (Φ_s h)^[m] and glued flow Φ_glued m on [-τ', m*h + τ']!
  let τ' : ℝ := τ / 3
  have hτ' : 0 < τ' := by positivity
  let S_step : ℕ → E → E := fun m => (Φ_s h)^[m]
  let Φ_glued : ℕ → ℝ → E → E := fun m =>
    Nat.rec (fun t x => Φ_s t x)
      (fun m prev t x => if t ≤ (m : ℝ) * h then prev t x else Φ_s (t - (m : ℝ) * h) (S_step m x)) m
  have hS_ind : ∀ m : ℕ, m ≤ M →
      (∀ x ∈ U_init, S_step m x ∈ K_box) ∧
      (ContDiffOn ℝ ∞ (S_step m) U_init) ∧
      (∀ x ∈ U_init, Φ_glued m 0 x = x) ∧
      (∀ x ∈ U_init, ∀ t ∈ Icc (-τ') ((m : ℝ) * h + τ'),
        Φ_glued m t x ∈ W ∧ HasDerivAt (fun s => Φ_glued m s x) (V (Φ_glued m t x)) t) ∧
      (∀ x ∈ U_init, ∀ j ≤ m, ∀ t ∈ Icc ((j : ℝ) * h - τ') ((j : ℝ) * h + τ'),
        Φ_glued m t x = Φ_s (t - (j : ℝ) * h) (S_step j x)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun x hx => hU_sub hx, contDiffOn_id,
        fun x hx => hΦ_s0 x (hK_U_box (hU_sub hx)),
        fun x hx t ht => hΦ_s_ode x (hK_U_box (hU_sub hx)) t
          ⟨by dsimp only [τ'] at ht; linarith [ht.1, hτ], by dsimp only [τ'] at ht; linarith [ht.2, hτ]⟩,
        fun x _ j hj t _ => by
          have hj0 : j = 0 := Nat.le_zero.mp hj
          subst hj0; simp [Φ_glued, S_step]⟩
    | succ m ihm =>
      intro hm
      obtain ⟨hSm_K, hSm_cd, hΦm0, hΦm_ode, hΦm_loc⟩ := ihm (by omega)
      have hΦ1_eq_left : ∀ x ∈ U_init, ∀ t ∈ Icc (-τ') ((m : ℝ) * h + τ'),
          Φ_glued (m + 1) t x = Φ_glued m t x := by
        intro x hx t ht
        change (if t ≤ (m : ℝ) * h then Φ_glued m t x else Φ_s (t - (m : ℝ) * h) (S_step m x)) = Φ_glued m t x
        split_ifs with hle
        · rfl
        · exact (hΦm_loc x hx m le_rfl t ⟨by linarith, ht.2⟩).symm
      have hΦ1_eq_right : ∀ x ∈ U_init, ∀ t ∈ Icc ((m : ℝ) * h - τ') (((m + 1 : ℕ) : ℝ) * h + τ'),
          Φ_glued (m + 1) t x = Φ_s (t - (m : ℝ) * h) (S_step m x) := by
        intro x hx t ht
        change (if t ≤ (m : ℝ) * h then Φ_glued m t x else Φ_s (t - (m : ℝ) * h) (S_step m x)) = _
        split_ifs with hle
        · exact hΦm_loc x hx m le_rfl t ⟨ht.1, by linarith⟩
        · rfl
      have hΦ1_0 : ∀ x ∈ U_init, Φ_glued (m + 1) 0 x = x := fun x hx => by
        rw [hΦ1_eq_left x hx 0 ⟨by linarith, by positivity⟩]
        exact hΦm0 x hx
      have hΦ1_ode : ∀ x ∈ U_init, ∀ t ∈ Icc (-τ') (((m + 1 : ℕ) : ℝ) * h + τ'),
          Φ_glued (m + 1) t x ∈ W ∧ HasDerivAt (fun s => Φ_glued (m + 1) s x) (V (Φ_glued (m + 1) t x)) t := by
        intro x hx t ht
        by_cases hlt : t < (m : ℝ) * h + τ' / 2
        · have ht_m : t ∈ Icc (-τ') ((m : ℝ) * h + τ') := ⟨ht.1, by linarith⟩
          have hev : (fun s => Φ_glued (m + 1) s x) =ᶠ[𝓝 t] fun s => Φ_glued m s x := by
            filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-2 * τ') ((m : ℝ) * h + τ') from
              ⟨by linarith [ht.1, hτ'], by linarith⟩)] with s hs
            change (if s ≤ (m : ℝ) * h then Φ_glued m s x else Φ_s (s - (m : ℝ) * h) (S_step m x)) = Φ_glued m s x
            split_ifs with hsl
            · rfl
            · exact (hΦm_loc x hx m le_rfl s ⟨by linarith [hsl, hτ'], hs.2.le⟩).symm
          rw [hΦ1_eq_left x hx t ht_m]
          exact ⟨(hΦm_ode x hx t ht_m).1, (hΦm_ode x hx t ht_m).2.congr_of_eventuallyEq hev⟩
        · push Not at hlt
          have ht_r : t ∈ Icc ((m : ℝ) * h - τ') (((m + 1 : ℕ) : ℝ) * h + τ') :=
            ⟨by linarith, ht.2⟩
          have ht_s : t - (m : ℝ) * h ∈ Icc (-τ) τ := by
            push_cast at ht; dsimp only [τ'] at ht hlt; constructor <;> linarith [ht.2, hh_le, hτ]
          have hev : (fun s => Φ_glued (m + 1) s x) =ᶠ[𝓝 t]
              fun s => Φ_s (s - (m : ℝ) * h) (S_step m x) := by
            filter_upwards [Ioi_mem_nhds (show (m : ℝ) * h < t by linarith [hlt, hτ'])] with s (hs : (m : ℝ) * h < s)
            change (if s ≤ (m : ℝ) * h then _ else _) = _
            split_ifs with hsl
            · linarith
            · rfl
          rw [hΦ1_eq_right x hx t ht_r]
          have hq : S_step m x ∈ U_box := hK_U_box (hSm_K x hx)
          refine ⟨(hΦ_s_ode _ hq _ ht_s).1, ?_⟩
          have hd : HasDerivAt (fun s => Φ_s (s - (m : ℝ) * h) (S_step m x))
              (V (Φ_s (t - (m : ℝ) * h) (S_step m x))) t := by
            simpa [Function.comp_def] using
              (hΦ_s_ode _ hq _ ht_s).2.scomp t ((hasDerivAt_id t).sub_const ((m : ℝ) * h))
          exact hd.congr_of_eventuallyEq hev
      have hS1_K : ∀ x ∈ U_init, S_step (m + 1) x ∈ K_box := by
        intro x hx
        have ht1 : ((m + 1 : ℕ) : ℝ) * h ∈ Icc 0 T := by
          refine ⟨by positivity, ?_⟩
          calc ((m + 1 : ℕ) : ℝ) * h ≤ (M : ℝ) * h :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hh_pos.le
            _ = T := hMh
        have hres := hstay x hx (((m + 1 : ℕ) : ℝ) * h) ht1 (fun t => Φ_glued (m + 1) t x)
          (hΦ1_0 x hx) (fun t ht => hΦ1_ode x hx t ⟨by linarith [ht.1, hτ'], by linarith [ht.2, hτ']⟩)
        have hend : Φ_glued (m + 1) (((m + 1 : ℕ) : ℝ) * h) x = S_step (m + 1) x := by
          rw [hΦ1_eq_right x hx _ ⟨by push_cast; linarith [hh_pos, hτ'], by linarith⟩]
          have hsub : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
          rw [hsub]; exact (Function.iterate_succ_apply' (Φ_s h) m x).symm
        rwa [hend] at hres
      have hS1_cd : ContDiffOn ℝ ∞ (S_step (m + 1)) U_init := by
        have heq : S_step (m + 1) = Φ_s h ∘ S_step m := Function.iterate_succ' (Φ_s h) m
        rw [heq]
        have hΦh_cd : ContDiffOn ℝ ∞ (Φ_s h) U_box :=
          contDiffOn_flow hW hU_box_open hV hτ.le hΦ_s0 hΦ_s_ode ⟨by linarith, by linarith⟩
        exact hΦh_cd.comp hSm_cd fun x hx => hK_U_box (hSm_K x hx)
      have hΦ1_loc : ∀ x ∈ U_init, ∀ j ≤ m + 1,
          ∀ t ∈ Icc ((j : ℝ) * h - τ') ((j : ℝ) * h + τ'),
            Φ_glued (m + 1) t x = Φ_s (t - (j : ℝ) * h) (S_step j x) := by
        intro x hx j hj t ht
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · have ht_lo : (m : ℝ) * h - τ' ≤ t := by
            have h1 := ht.1; push_cast at h1; linarith [hh_pos]
          rw [hΦ1_eq_right x hx t ⟨ht_lo, ht.2⟩]
          have heq_t : t - (m : ℝ) * h = h + (t - ((m + 1 : ℕ) : ℝ) * h) := by push_cast; ring
          have hS_next : S_step (m + 1) x = Φ_s h (S_step m x) := Function.iterate_succ_apply' (Φ_s h) m x
          rw [heq_t, hS_next]
          refine hsemi (S_step m x) (hK_U_box (hSm_K x hx)) h (t - ((m + 1 : ℕ) : ℝ) * h) ?_
            (hS_next ▸ hK_U_box (hS1_K x hx))
          rw [abs_of_pos hh_pos]
          have h2 : |t - ((m + 1 : ℕ) : ℝ) * h| ≤ τ' := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
          dsimp only [τ'] at h2; linarith
        · have hjle : j ≤ m := Nat.lt_succ_iff.mp hjlt
          have ht_m : t ∈ Icc (-τ') ((m : ℝ) * h + τ') := by
            have hjm : (j : ℝ) * h ≤ (m : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hjle) hh_pos.le
            have hj0 : 0 ≤ (j : ℝ) * h := by positivity
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [hΦ1_eq_left x hx t ht_m]
          exact hΦm_loc x hx j hjle t ht
      exact ⟨hS1_K, hS1_cd, hΦ1_0, hΦ1_ode, hΦ1_loc⟩
  obtain ⟨hSM_K, hSM_cd, hΦM0, hΦM_ode, hΦM_loc⟩ := hS_ind M le_rfl
  rw [hMh] at hΦM_ode
  -- Prove joint C^∞ smoothness of Φ_glued M on Ioo (-τ') (T + τ') ×ˢ U_init!
  have hΦM_cd : ContDiffOn ℝ ∞ (Function.uncurry (Φ_glued M)) (Ioo (-τ') (T + τ') ×ˢ U_init) := by
    intro ⟨t, x⟩ hp
    let j : ℕ := if t ≤ 0 then 0 else min M (Nat.floor (t / h))
    have hj_le : j ≤ M := by
      dsimp only [j]; split_ifs
      · exact Nat.zero_le M
      · exact min_le_left _ _
    have ht_in : t ∈ Ioo ((j : ℝ) * h - τ') ((j : ℝ) * h + τ') := by
      dsimp only [j]
      split_ifs with ht0
      · simp only [Nat.cast_zero, zero_mul, zero_sub, zero_add]
        exact ⟨hp.1.1, by linarith [ht0, hτ']⟩
      · push Not at ht0
        by_cases hfl : M ≤ Nat.floor (t / h)
        · rw [min_eq_left hfl, hMh]
          have h1 : (M : ℝ) ≤ (Nat.floor (t / h) : ℝ) := by exact_mod_cast hfl
          have h2 : (Nat.floor (t / h) : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0.le hh_pos.le)
          have h3 : T ≤ t := by
            have := (le_div_iff₀ hh_pos).mp (h1.trans h2); linarith
          exact ⟨by linarith [h3, hτ'], hp.1.2⟩
        · rw [min_eq_right (le_of_not_ge hfl)]
          have hlo : (Nat.floor (t / h) : ℝ) ≤ t / h := Nat.floor_le (div_nonneg ht0.le hh_pos.le)
          have hhi : t / h < (Nat.floor (t / h) : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
          have h1 : (Nat.floor (t / h) : ℝ) * h ≤ t := (le_div_iff₀ hh_pos).mp hlo
          have h2 : t < ((Nat.floor (t / h) : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp hhi
          exact ⟨by linarith [h1, hτ'], by dsimp only [τ']; linarith [h2, hh_le]⟩
    have hSj_cd : ContDiffOn ℝ ∞ (S_step j) U_init := (hS_ind j hj_le).2.1
    have hSj_K : ∀ y ∈ U_init, S_step j y ∈ K_box := (hS_ind j hj_le).1
    have hloc_cd : ContDiffOn ℝ ∞ (fun q : ℝ × E => Φ_s (q.1 - (j : ℝ) * h) (S_step j q.2))
        (Ioo ((j : ℝ) * h - τ') ((j : ℝ) * h + τ') ×ˢ U_init) := by
      have harg : ContDiffOn ℝ ∞ (fun q : ℝ × E => (q.1 - (j : ℝ) * h, S_step j q.2))
          (Ioo ((j : ℝ) * h - τ') ((j : ℝ) * h + τ') ×ˢ U_init) :=
        (contDiffOn_fst.sub contDiffOn_const).prodMk (hSj_cd.comp contDiffOn_snd fun _ hq => hq.2)
      exact hΦ_s_cd.comp harg fun q hq =>
        ⟨⟨by dsimp only [τ'] at hq; linarith [hq.1.1, hτ], by dsimp only [τ'] at hq; linarith [hq.1.2, hτ]⟩,
          hK_U_box (hSj_K q.2 hq.2)⟩
    have hloc_at : ContDiffAt ℝ ∞ (fun q : ℝ × E => Φ_s (q.1 - (j : ℝ) * h) (S_step j q.2)) (t, x) :=
      hloc_cd.contDiffAt ((isOpen_Ioo.prod hU_open).mem_nhds ⟨ht_in, hp.2⟩)
    have hev : Function.uncurry (Φ_glued M) =ᶠ[𝓝 (t, x)]
        fun q : ℝ × E => Φ_s (q.1 - (j : ℝ) * h) (S_step j q.2) := by
      filter_upwards [(isOpen_Ioo.prod hU_open).mem_nhds ⟨ht_in, hp.2⟩] with q hq
      exact hΦM_loc q.2 hq.2 j hj_le q.1 (Ioo_subset_Icc_self hq.1)
    exact (hloc_at.congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨τ', hτ', Φ_glued M, hΦM0, hΦM_ode, hΦM_cd⟩

private lemma gronwallBound_nonneg' {δ K ε t : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    0 ≤ gronwallBound δ K ε t := by
  unfold gronwallBound
  split_ifs with hK0
  · nlinarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp : 1 ≤ Real.exp (K * t) := Real.one_le_exp (mul_nonneg hK ht)
    have h1 : 0 ≤ δ * Real.exp (K * t) := by positivity
    have h2 : 0 ≤ ε / K * (Real.exp (K * t) - 1) := mul_nonneg (div_nonneg hε hK) (by linarith)
    linarith

private lemma gronwallBound_mono_right' {δ K ε t₁ t₂ : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hle : t₁ ≤ t₂) : gronwallBound δ K ε t₁ ≤ gronwallBound δ K ε t₂ := by
  unfold gronwallBound
  split_ifs with hK0
  · nlinarith
  · have hK_pos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hexp : Real.exp (K * t₁) ≤ Real.exp (K * t₂) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hK)
    have h1 : δ * Real.exp (K * t₁) ≤ δ * Real.exp (K * t₂) := mul_le_mul_of_nonneg_left hexp hδ
    have h2 : ε / K * (Real.exp (K * t₁) - 1) ≤ ε / K * (Real.exp (K * t₂) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε hK)
    linarith

/-- **Uniform `C^K` Spatial Derivative Bounds for a Time-Dependent ODE Flow (`flow_iteratedFDeriv_bound`):**
If `Ψ : ℝ → E → E` is jointly `C^∞` on `Ioo (-τ') T' ×ˢ U` (`0 ≤ T < T'`, `0 < τ'`), solves
`Ψ 0 x = x` and `∂_t Ψ t x = W t (Ψ t x)` on `Icc 0 T` inside an open set `W_dom`, and
`‖iteratedFDeriv ℝ j (W t) y‖ ≤ B` for `1 ≤ j ≤ K` on `Icc 0 T ×ˢ W_dom`, then
`‖iteratedFDeriv ℝ k (Ψ t) x‖ ≤ M k` for `1 ≤ k ≤ K` with `M k ≥ 1` depending ONLY on `K, T, B`! -/
theorem flow_iteratedFDeriv_bound.{u} (K : ℕ) {T B : ℝ} (_hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ M : ℕ → ℝ, (∀ k, 1 ≤ M k) ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W_dom U : Set E} (_hW : IsOpen W_dom) (_hU : IsOpen U)
        {τ' T' : ℝ} (_hτ' : 0 < τ') (_hT' : T < T')
        {W : ℝ → E → E}
        (_hW_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W t) W_dom)
        (_hW_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ K →
          ‖iteratedFDeriv ℝ j (W t) y‖ ≤ B)
        {Ψ : ℝ → E → E}
        (_hΨ_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ) (Ioo (-τ') T' ×ˢ U))
        (_hΨ0 : ∀ x ∈ U, Ψ 0 x = x)
        (_hΨ_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
          Ψ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ s x) (W t (Ψ t x)) t),
        ∀ k, 1 ≤ k → k ≤ K → ∀ t ∈ Icc 0 T, ∀ x ∈ U,
          ‖iteratedFDeriv ℝ k (Ψ t) x‖ ≤ M k := by
  classical
  induction K with
  | zero =>
    exact ⟨fun _ => 1, fun _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ k hk1 hk0 => by omega⟩
  | succ K ih =>
    obtain ⟨M_prev, hM_prev_ge1, hM_prev_bd⟩ := ih
    let k := K + 1
    let D_prev : ℝ := ∑ l ∈ Finset.range k, M_prev l + 1
    have hD_prev_ge1 : 1 ≤ D_prev := by
      have : 0 ≤ ∑ l ∈ Finset.range k, M_prev l := Finset.sum_nonneg fun l _ => by linarith [hM_prev_ge1 l]
      linarith
    let C_rem : ℝ := (Fintype.card (OrderedFinpartition k) : ℝ) * B * D_prev ^ k
    have hC_rem_nn : 0 ≤ C_rem := by positivity
    let M_k : ℝ := max 1 (gronwallBound 1 B C_rem T)
    refine ⟨fun i => if i ≤ K then M_prev i else M_k,
      fun i => by dsimp only; split_ifs; exact hM_prev_ge1 i; exact le_max_left _ _,
      fun {E} _ _ {W_dom U} hW hU {τ' T'} hτ' hT' {W} hW_cd hW_bd {Ψ} hΨ_cd hΨ0 hΨ_ode => ?_⟩
    have hprev := hM_prev_bd hW hU hτ' hT' hW_cd
      (fun t ht y hy j hj1 hjK => hW_bd t ht y hy j hj1 (by omega)) hΨ_cd hΨ0 hΨ_ode
    intro i hi1 hiK t ht x hx
    dsimp only
    split_ifs with hi_le
    · exact hprev i hi1 hi_le t ht x hx
    · have hik : i = k := by omega
      subst hik
      have hI_open : IsOpen (Ioo (-τ') T') := isOpen_Ioo
      have hsub_I : Icc 0 T ⊆ Ioo (-τ') T' := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hf_cd := contDiffOn_iteratedFDeriv_param hI_open hU hΨ_cd k
      have hf_cont : ContinuousOn (fun τ => iteratedFDeriv ℝ k (Ψ τ) x) (Icc 0 T) :=
        hf_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          fun s hs => ⟨hsub_I hs, hx⟩
      have hf_deriv : ∀ τ ∈ Icc 0 T,
          HasDerivAt (fun s => iteratedFDeriv ℝ k (Ψ s) x)
            (iteratedFDeriv ℝ k (W τ ∘ Ψ τ) x) τ := by
        intro τ hτ
        have hd := hasDerivAt_iteratedFDeriv_param hI_open hU hΨ_cd k τ (hsub_I hτ) x hx
        have hev : (fun y => deriv (fun s => Ψ s y) τ) =ᶠ[𝓝 x] (W τ ∘ Ψ τ) := by
          filter_upwards [hU.mem_nhds hx] with y hy
          exact (hΨ_ode y hy τ hτ).2.deriv
        rwa [eventuallyEq_iteratedFDeriv hev k] at hd
      have h0_bd : ‖iteratedFDeriv ℝ k (Ψ 0) x‖ ≤ 1 := by
        have hev0 : Ψ 0 =ᶠ[𝓝 x] id := by
          filter_upwards [hU.mem_nhds hx] with y hy; exact hΨ0 y hy
        rw [eventuallyEq_iteratedFDeriv hev0 k]
        cases K with
        | zero =>
          have h1 : iteratedFDeriv ℝ 1 (id : E → E) x =
              (continuousMultilinearCurryFin1 ℝ E E).symm (ContinuousLinearMap.id ℝ E) := by
            ext v; simp [iteratedFDeriv_one_apply]
          rw [show k = 1 from rfl, h1, LinearIsometryEquiv.norm_map]
          exact ContinuousLinearMap.norm_id_le
        | succ K' =>
          have h0 : iteratedFDeriv ℝ (K' + 2) (id : E → E) x = 0 := by
            have h1_const : iteratedFDeriv ℝ 1 (id : E → E) =
                fun _ => (continuousMultilinearCurryFin1 ℝ E E).symm (ContinuousLinearMap.id ℝ E) := by
              ext y v; simp [iteratedFDeriv_one_apply]
            have h2_zero : iteratedFDeriv ℝ 2 (id : E → E) = 0 := by
              funext y; ext v
              rw [iteratedFDeriv_succ_apply_left (n := 1), h1_const, fderiv_const_apply]; simp
            have hge2 : ∀ m : ℕ, iteratedFDeriv ℝ (m + 2) (id : E → E) = 0 := by
              intro m
              induction m with
              | zero => exact h2_zero
              | succ m ihm =>
                funext y; ext v
                rw [iteratedFDeriv_succ_apply_left (n := m + 2), ihm]
                have hf0 : fderiv ℝ (0 : E → E [×(m + 2)]→L[ℝ] E) y = 0 := fderiv_const_apply 0
                rw [hf0]; simp
            exact congrFun (hge2 K') x
          rw [show k = K' + 2 from rfl, h0, norm_zero]; exact zero_le_one
      have hode_bd : ∀ τ ∈ Ico 0 T,
          ‖iteratedFDeriv ℝ k (W τ ∘ Ψ τ) x‖ ≤ B * ‖iteratedFDeriv ℝ k (Ψ τ) x‖ + C_rem := by
        intro τ hτ_co
        have hτ := Ico_subset_Icc_self hτ_co
        have hΨτ_at : ContDiffAt ℝ ∞ (Ψ τ) x := by
          have hslice : ContDiffOn ℝ ∞ (Ψ τ) U :=
            hΨ_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hsub_I hτ, hy⟩
          exact hslice.contDiffAt (hU.mem_nhds hx)
        have hWτ_at : ContDiffAt ℝ ∞ (W τ) (Ψ τ x) :=
          (hW_cd τ hτ).contDiffAt (hW.mem_nhds (hΨ_ode x hx τ hτ).1)
        rw [iteratedFDeriv_comp_split_top hWτ_at hΨτ_at (by omega : 1 ≤ k)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have hfd : ‖fderiv ℝ (W τ) (Ψ τ x)‖ ≤ B := by
            have h1 := hW_bd τ hτ (Ψ τ x) (hΨ_ode x hx τ hτ).1 1 le_rfl (by omega)
            rwa [norm_iteratedFDeriv_one] at h1
          exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
            (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
        · set S_rem : Finset (OrderedFinpartition k) :=
            Finset.univ.filter (fun c => c ≠ indiscretePartition k (by omega))
          refine (norm_sum_le S_rem _).trans ?_
          have hterm : ∀ c ∈ S_rem,
              ‖(ftaylorSeries ℝ (W τ) (Ψ τ x)).compAlongOrderedFinpartition
                (ftaylorSeries ℝ (Ψ τ) x) c‖ ≤ B * D_prev ^ k := by
            intro c hc
            have ⟨hlen_ge2, hps_lt⟩ := ne_indiscretePartition_props (by omega : 1 ≤ k) (Finset.mem_filter.mp hc).2
            refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
            have h1 : ‖ftaylorSeries ℝ (W τ) (Ψ τ x) c.length‖ ≤ B :=
              hW_bd τ hτ (Ψ τ x) (hΨ_ode x hx τ hτ).1 c.length (by omega) c.length_le
            have h2 : (∏ j : Fin c.length, ‖ftaylorSeries ℝ (Ψ τ) x (c.partSize j)‖) ≤ D_prev ^ k := by
              calc ∏ j : Fin c.length, ‖ftaylorSeries ℝ (Ψ τ) x (c.partSize j)‖
                  ≤ D_prev ^ Fintype.card (Fin c.length) :=
                    prod_norm_le_pow (by linarith) (fun _ => norm_nonneg _)
                      (fun j => by
                        have hj_lt : c.partSize j < k := hps_lt j
                        have hj1 : 1 ≤ c.partSize j := c.partSize_pos j
                        have hbd := hprev (c.partSize j) hj1 (by omega) τ hτ x hx
                        have hle : M_prev (c.partSize j) ≤ D_prev := by
                          have hsum := Finset.single_le_sum (f := M_prev)
                            (fun l _ => by linarith [hM_prev_ge1 l]) (Finset.mem_range.mpr hj_lt)
                          dsimp only [D_prev]; linarith
                        exact hbd.trans hle)
                _ = D_prev ^ c.length := by simp
                _ ≤ D_prev ^ k := pow_le_pow_right₀ hD_prev_ge1 c.length_le
            exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hB
          calc _ ≤ ∑ _c ∈ S_rem, B * D_prev ^ k := Finset.sum_le_sum hterm
            _ = (S_rem.card : ℝ) * (B * D_prev ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Fintype.card (OrderedFinpartition k) : ℝ) * (B * D_prev ^ k) := by
                have hcard : (S_rem.card : ℝ) ≤ (Fintype.card (OrderedFinpartition k) : ℝ) := by
                  exact_mod_cast Finset.card_le_univ S_rem
                exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C_rem := by dsimp only [C_rem]; ring
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont
        (fun τ hτ => (hf_deriv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) h0_bd hode_bd t ht
      rw [sub_zero] at hgron
      have hmono : gronwallBound 1 B C_rem t ≤ gronwallBound 1 B C_rem T :=
        gronwallBound_mono_right' zero_le_one hB hC_rem_nn ht.2
      exact (hgron.trans hmono).trans (le_max_right _ _)

/-- Helper for the inductive step `k ≥ 1` of `flow_iteratedFDeriv_diff_bound`. -/
private lemma flow_iteratedFDeriv_diff_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W_dom U : Set E} (hW_open : IsOpen W_dom) (hW_conv : Convex ℝ W_dom) (hU : IsOpen U)
    {T τ' T' B D Δ_c ε : ℝ} (_hT : 0 ≤ T) (hB : 0 ≤ B) (hD_ge1 : 1 ≤ D)
    (hΔ_c_nn : 0 ≤ Δ_c) (hε : 0 ≤ ε) (hτ' : 0 < τ') (hT' : T < T')
    {W₀ W₁ : ℝ → E → E} {Ψ₀ Ψ₁ : ℝ → E → E} {k : ℕ} (hk1 : 1 ≤ k)
    (hW₀_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₀ t) W_dom)
    (hW₁_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₁ t) W_dom)
    (hW₀_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ k + 1 →
      ‖iteratedFDeriv ℝ j (W₀ t) y‖ ≤ B)
    (hdiff_W : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (fun z => W₁ t z - W₀ t z) y‖ ≤ ε)
    (hΨ₀_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₀) (Ioo (-τ') T' ×ˢ U))
    (hΨ₁_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₁) (Ioo (-τ') T' ×ˢ U))
    (hΨ₀0 : ∀ x ∈ U, Ψ₀ 0 x = x) (hΨ₁0 : ∀ x ∈ U, Ψ₁ 0 x = x)
    (hΨ₀_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
      Ψ₀ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₀ s x) (W₀ t (Ψ₀ t x)) t)
    (hΨ₁_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
      Ψ₁ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₁ s x) (W₁ t (Ψ₁ t x)) t)
    (hD_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ U, ∀ l, 1 ≤ l → l ≤ k →
      ‖iteratedFDeriv ℝ l (Ψ₀ t) x‖ ≤ D ∧ ‖iteratedFDeriv ℝ l (Ψ₁ t) x‖ ≤ D)
    (hprev_diff : ∀ l < k, ∀ t ∈ Icc 0 T, ∀ x ∈ U,
      ‖iteratedFDeriv ℝ l (fun y => Ψ₁ t y - Ψ₀ t y) x‖ ≤ Δ_c * ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : E} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ k (fun y => Ψ₁ t y - Ψ₀ t y) x‖ ≤
      gronwallBound 0 B
        ((Nat.factorial k : ℝ) * D ^ k +
          (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1) + 1) * B * D ^ k) * Δ_c) T * ε := by
  classical
  let c_inhom : ℝ := (Nat.factorial k : ℝ) * D ^ k +
    (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1) + 1) * B * D ^ k) * Δ_c
  have hc_inhom_nn : 0 ≤ c_inhom := by positivity
  have hI_open : IsOpen (Ioo (-τ') T') := isOpen_Ioo
  have hsub_I : Icc 0 T ⊆ Ioo (-τ') T' := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  let Ψ_diff : ℝ → E → E := fun τ y => Ψ₁ τ y - Ψ₀ τ y
  have hΨ_diff_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ_diff) (Ioo (-τ') T' ×ˢ U) :=
    hΨ₁_cd.sub hΨ₀_cd
  have hf_cd := contDiffOn_iteratedFDeriv_param hI_open hU hΨ_diff_cd k
  have hf_cont : ContinuousOn (fun τ => iteratedFDeriv ℝ k (Ψ_diff τ) x) (Icc 0 T) :=
    hf_cd.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs => ⟨hsub_I hs, hx⟩
  have hf_deriv : ∀ τ ∈ Icc 0 T,
      HasDerivAt (fun s => iteratedFDeriv ℝ k (Ψ_diff s) x)
        (iteratedFDeriv ℝ k (fun y => W₁ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x) τ := by
    intro τ hτ
    have hd := hasDerivAt_iteratedFDeriv_param hI_open hU hΨ_diff_cd k τ (hsub_I hτ) x hx
    have hev : (fun y => deriv (fun s => Ψ_diff s y) τ) =ᶠ[𝓝 x]
        fun y => W₁ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ((hΨ₁_ode y hy τ hτ).2.sub (hΨ₀_ode y hy τ hτ).2).deriv
    rwa [eventuallyEq_iteratedFDeriv hev k] at hd
  have h0_bd : ‖iteratedFDeriv ℝ k (Ψ_diff 0) x‖ ≤ 0 := by
    have hev0 : Ψ_diff 0 =ᶠ[𝓝 x] (fun _ : E => (0 : E)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      simp [Ψ_diff, hΨ₁0 y hy, hΨ₀0 y hy]
    rw [eventuallyEq_iteratedFDeriv hev0 k]
    simp [iteratedFDeriv_const_of_ne (by omega : k ≠ 0)]
  have hode_bd : ∀ τ ∈ Ico 0 T,
      ‖iteratedFDeriv ℝ k (fun y => W₁ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x‖ ≤
        B * ‖iteratedFDeriv ℝ k (Ψ_diff τ) x‖ + c_inhom * ε := by
    intro τ hτ_co
    have hτ := Ico_subset_Icc_self hτ_co
    have hΨ₀_at : ContDiffAt ℝ ∞ (Ψ₀ τ) x :=
      (hΨ₀_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hsub_I hτ, hy⟩).contDiffAt (hU.mem_nhds hx)
    have hΨ₁_at : ContDiffAt ℝ ∞ (Ψ₁ τ) x :=
      (hΨ₁_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hsub_I hτ, hy⟩).contDiffAt (hU.mem_nhds hx)
    have hW₀_at : ContDiffAt ℝ ∞ (W₀ τ) (Ψ₀ τ x) :=
      (hW₀_cd τ hτ).contDiffAt (hW_open.mem_nhds (hΨ₀_ode x hx τ hτ).1)
    have hW₀_at1 : ContDiffAt ℝ ∞ (W₀ τ) (Ψ₁ τ x) :=
      (hW₀_cd τ hτ).contDiffAt (hW_open.mem_nhds (hΨ₁_ode x hx τ hτ).1)
    have hWdiff_cd : ContDiffOn ℝ ∞ (fun z => W₁ τ z - W₀ τ z) W_dom :=
      (hW₁_cd τ hτ).sub (hW₀_cd τ hτ)
    have hWdiff_at : ContDiffAt ℝ ∞ (fun z => W₁ τ z - W₀ τ z) (Ψ₁ τ x) :=
      hWdiff_cd.contDiffAt (hW_open.mem_nhds (hΨ₁_ode x hx τ hτ).1)
    have hW₀_diff_at : ContDiffAt ℝ ∞ (fun y => W₀ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x :=
      (hW₀_at1.comp x hΨ₁_at).sub (hW₀_at.comp x hΨ₀_at)
    have hfun_split : (fun y => W₁ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) =
        ((fun z => W₁ τ z - W₀ τ z) ∘ Ψ₁ τ) + (fun y => W₀ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) := by
      ext y; simp
    rw [hfun_split, iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k)
      ((hWdiff_at.comp x hΨ₁_at).of_le (by simp)) (hW₀_diff_at.of_le (by simp))]
    have hterm1 : ‖iteratedFDeriv ℝ k ((fun z => W₁ τ z - W₀ τ z) ∘ Ψ₁ τ) x‖ ≤
        (Nat.factorial k : ℝ) * ε * D ^ k := by
      obtain ⟨V_x, hVx_open, hxVx, hVxU, hVxW⟩ :
          ∃ V_x, IsOpen V_x ∧ x ∈ V_x ∧ V_x ⊆ U ∧ MapsTo (Ψ₁ τ) V_x W_dom := by
        have hpre := hΨ₁_at.continuousAt.preimage_mem_nhds (hW_open.mem_nhds (hΨ₁_ode x hx τ hτ).1)
        rcases _root_.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hx) hpre) with ⟨V_x, hVx_sub, hVx_open, hxVx⟩
        exact ⟨V_x, hVx_open, hxVx, fun y hy => (hVx_sub hy).1, fun y hy => (hVx_sub hy).2⟩
      have hΨ₁_on : ContDiffOn ℝ ∞ (Ψ₁ τ) V_x :=
        (hΨ₁_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨hsub_I hτ, hy⟩).mono hVxU
      have h1 := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := ∞)
        hWdiff_cd hΨ₁_on
        (by simp) hW_open.uniqueDiffOn hVx_open.uniqueDiffOn hVxW hxVx
        (C := ε) (D := D)
        (fun j hj => by
          rw [iteratedFDerivWithin_of_isOpen j hW_open (hΨ₁_ode x hx τ hτ).1]
          exact hdiff_W τ hτ (Ψ₁ τ x) (hΨ₁_ode x hx τ hτ).1 j hj)
        (fun j hj1 hjk => by
          rw [iteratedFDerivWithin_of_isOpen j hVx_open hxVx]
          exact (hD_bd τ hτ x hx j hj1 hjk).2.trans (le_self_pow₀ hD_ge1 (by omega)))
      rwa [iteratedFDerivWithin_of_isOpen k hVx_open hxVx] at h1
    have hterm2_split := norm_iteratedFDeriv_comp_sub_comp_split_le hW_open hW_conv
      (hW₀_cd τ hτ) hΨ₀_at hΨ₁_at (hΨ₀_ode x hx τ hτ).1 (hΨ₁_ode x hx τ hτ).1
      hk1 hB hD_ge1 (mul_nonneg hΔ_c_nn hε)
      (fun j hj1 hjk y hy => hW₀_bd τ hτ y hy j hj1 hjk)
      (fun l hl1 hlk => hD_bd τ hτ x hx l hl1 hlk)
      (fun l hlk => hprev_diff l hlk τ hτ x hx)
    have hlead2 : ‖(fderiv ℝ (W₀ τ) (Ψ₁ τ x)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (Ψ_diff τ) x)‖ ≤ B * ‖iteratedFDeriv ℝ k (Ψ_diff τ) x‖ := by
      have hfd : ‖fderiv ℝ (W₀ τ) (Ψ₁ τ x)‖ ≤ B := by
        have h1 := hW₀_bd τ hτ (Ψ₁ τ x) (hΨ₁_ode x hx τ hτ).1 1 le_rfl (by omega)
        rwa [norm_iteratedFDeriv_one] at h1
      exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
        (mul_le_mul_of_nonneg_right hfd (norm_nonneg _))
    have hterm2 : ‖iteratedFDeriv ℝ k (fun y => W₀ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x‖ ≤
        B * ‖iteratedFDeriv ℝ k (Ψ_diff τ) x‖ +
          (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1) + 1) * B * D ^ k) * (Δ_c * ε) := by
      have htri := norm_add_le
        (iteratedFDeriv ℝ k (fun y => W₀ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x -
          (fderiv ℝ (W₀ τ) (Ψ₁ τ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ k (Ψ_diff τ) x))
        ((fderiv ℝ (W₀ τ) (Ψ₁ τ x)).compContinuousMultilinearMap (iteratedFDeriv ℝ k (Ψ_diff τ) x))
      rw [sub_add_cancel] at htri
      linarith only [htri, hterm2_split, hlead2]
    have htri_all := norm_add_le
      (iteratedFDeriv ℝ k ((fun z => W₁ τ z - W₀ τ z) ∘ Ψ₁ τ) x)
      (iteratedFDeriv ℝ k (fun y => W₀ τ (Ψ₁ τ y) - W₀ τ (Ψ₀ τ y)) x)
    have hce : (Nat.factorial k : ℝ) * ε * D ^ k +
        (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1) + 1) * B * D ^ k) * (Δ_c * ε) =
        c_inhom * ε := by dsimp only [c_inhom]; ring
    linarith only [htri_all, hterm1, hterm2, hce]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hf_cont
    (fun τ hτ => (hf_deriv τ (Ico_subset_Icc_self hτ)).hasDerivWithinAt) h0_bd hode_bd t ht
  rw [sub_zero] at hgron
  have hmono : gronwallBound 0 B (c_inhom * ε) t ≤ gronwallBound 0 B (c_inhom * ε) T :=
    gronwallBound_mono_right' le_rfl hB (mul_nonneg hc_inhom_nn hε) ht.2
  have hsc : gronwallBound 0 B (c_inhom * ε) T = gronwallBound 0 B c_inhom T * ε := by
    by_cases hB0 : B = 0
    · subst hB0; simp [gronwallBound]; ring
    · simp [gronwallBound, hB0]; ring
  exact (hgron.trans hmono).trans_eq hsc

/-- **Uniform `C^K` Flow Perturbation Bound (`flow_iteratedFDeriv_diff_bound`):**
Given two time-dependent `C^∞` vector fields `W₀, W₁` on a convex open set `W_dom`, with `W₀`
bounded in `C^{K+1}` by `B`, `W₁` bounded in `C^K` by `B₁`, and `W₁ - W₀` bounded in `C^K` by `ε`,
their flows `Ψ₀, Ψ₁` on `Icc 0 T ×ˢ U` satisfy `‖iteratedFDeriv ℝ k (Ψ₁ t - Ψ₀ t) x‖ ≤ C k * ε`
for ALL `k ≤ K`, with `C k ≥ 0` depending ONLY on `K, T, B, B₁`! -/
theorem flow_iteratedFDeriv_diff_bound.{u} (K : ℕ) {T B B₁ : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {W_dom U : Set E} (_hW_open : IsOpen W_dom) (_hW_conv : Convex ℝ W_dom) (_hU : IsOpen U)
        {τ' T' : ℝ} (_hτ' : 0 < τ') (_hT' : T < T')
        {W₀ W₁ : ℝ → E → E} {ε : ℝ} (_hε : 0 ≤ ε)
        (_hW₀_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₀ t) W_dom)
        (_hW₁_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₁ t) W_dom)
        (_hW₀_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ K + 1 →
          ‖iteratedFDeriv ℝ j (W₀ t) y‖ ≤ B)
        (_hW₁_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ K →
          ‖iteratedFDeriv ℝ j (W₁ t) y‖ ≤ B₁)
        (_hdiff_W : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j ≤ K,
          ‖iteratedFDeriv ℝ j (fun z => W₁ t z - W₀ t z) y‖ ≤ ε)
        {Ψ₀ Ψ₁ : ℝ → E → E}
        (_hΨ₀_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₀) (Ioo (-τ') T' ×ˢ U))
        (_hΨ₁_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₁) (Ioo (-τ') T' ×ˢ U))
        (_hΨ₀0 : ∀ x ∈ U, Ψ₀ 0 x = x) (_hΨ₁0 : ∀ x ∈ U, Ψ₁ 0 x = x)
        (_hΨ₀_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
          Ψ₀ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₀ s x) (W₀ t (Ψ₀ t x)) t)
        (_hΨ₁_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
          Ψ₁ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₁ s x) (W₁ t (Ψ₁ t x)) t),
        ∀ k ≤ K, ∀ t ∈ Icc 0 T, ∀ x ∈ U,
          ‖iteratedFDeriv ℝ k (fun y => Ψ₁ t y - Ψ₀ t y) x‖ ≤ C k * ε := by
  classical
  obtain ⟨M₀, hM₀_ge1, hM₀_bd⟩ := flow_iteratedFDeriv_bound.{u} K hT hB
  obtain ⟨M₁, hM₁_ge1, hM₁_bd⟩ := flow_iteratedFDeriv_bound.{u} K hT hB₁
  let D : ℝ := (∑ l ∈ Finset.range (K + 1), max (M₀ l) (M₁ l)) + 1
  have hD_ge1 : 1 ≤ D := by
    have : 0 ≤ ∑ l ∈ Finset.range (K + 1), max (M₀ l) (M₁ l) :=
      Finset.sum_nonneg fun l _ => le_trans (by linarith [hM₀_ge1 l]) (le_max_left _ _)
    linarith
  suffices hmain : ∀ m : ℕ, m ≤ K →
      ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
        ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
          {W_dom U : Set E} (_hW_open : IsOpen W_dom) (_hW_conv : Convex ℝ W_dom) (_hU : IsOpen U)
          {τ' T' : ℝ} (_hτ' : 0 < τ') (_hT' : T < T')
          {W₀ W₁ : ℝ → E → E} {ε : ℝ} (_hε : 0 ≤ ε)
          (_hW₀_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₀ t) W_dom)
          (_hW₁_cd : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (W₁ t) W_dom)
          (_hW₀_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ K + 1 →
            ‖iteratedFDeriv ℝ j (W₀ t) y‖ ≤ B)
          (_hW₁_bd : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ K →
            ‖iteratedFDeriv ℝ j (W₁ t) y‖ ≤ B₁)
          (_hdiff_W : ∀ t ∈ Icc 0 T, ∀ y ∈ W_dom, ∀ j ≤ K,
            ‖iteratedFDeriv ℝ j (fun z => W₁ t z - W₀ t z) y‖ ≤ ε)
          {Ψ₀ Ψ₁ : ℝ → E → E}
          (_hΨ₀_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₀) (Ioo (-τ') T' ×ˢ U))
          (_hΨ₁_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₁) (Ioo (-τ') T' ×ˢ U))
          (_hΨ₀0 : ∀ x ∈ U, Ψ₀ 0 x = x) (_hΨ₁0 : ∀ x ∈ U, Ψ₁ 0 x = x)
          (_hΨ₀_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
            Ψ₀ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₀ s x) (W₀ t (Ψ₀ t x)) t)
          (_hΨ₁_ode : ∀ x ∈ U, ∀ t ∈ Icc 0 T,
            Ψ₁ t x ∈ W_dom ∧ HasDerivAt (fun s => Ψ₁ s x) (W₁ t (Ψ₁ t x)) t),
          ∀ k ≤ m, ∀ t ∈ Icc 0 T, ∀ x ∈ U,
            ‖iteratedFDeriv ℝ k (fun y => Ψ₁ t y - Ψ₀ t y) x‖ ≤ C k * ε by
    exact hmain K le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => gronwallBound 0 B 1 T, fun _ => gronwallBound_nonneg' le_rfl hB zero_le_one hT,
      fun {E} _ _ {W_dom U} hW_open hW_conv hU {τ' T'} hτ' hT' {W₀ W₁ ε} hε
        hW₀_cd hW₁_cd hW₀_bd hW₁_bd hdiff_W {Ψ₀ Ψ₁} hΨ₀_cd hΨ₁_cd hΨ₀0 hΨ₁0 hΨ₀_ode hΨ₁_ode
        k hk t ht x hx => ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [norm_iteratedFDeriv_zero]
    have hc1 : ContinuousOn (fun τ => Ψ₁ τ x) (Icc 0 T) :=
      fun τ hτ => (hΨ₁_ode x hx τ hτ).2.continuousAt.continuousWithinAt
    have hc0 : ContinuousOn (fun τ => Ψ₀ τ x) (Icc 0 T) :=
      fun τ hτ => (hΨ₀_ode x hx τ hτ).2.continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun τ => Ψ₁ τ x - Ψ₀ τ x) (Icc 0 T) := hc1.sub hc0
    have hderiv : ∀ τ ∈ Ico 0 T,
        HasDerivWithinAt (fun s => Ψ₁ s x - Ψ₀ s x) (W₁ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x)) (Ici τ) τ :=
      fun τ hτ => ((hΨ₁_ode x hx τ (Ico_subset_Icc_self hτ)).2.sub
        (hΨ₀_ode x hx τ (Ico_subset_Icc_self hτ)).2).hasDerivWithinAt
    have h0 : ‖Ψ₁ 0 x - Ψ₀ 0 x‖ ≤ 0 := by rw [hΨ₁0 x hx, hΨ₀0 x hx, sub_self, norm_zero]
    have hbd : ∀ τ ∈ Ico 0 T,
        ‖W₁ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x)‖ ≤ B * ‖Ψ₁ τ x - Ψ₀ τ x‖ + ε := by
      intro τ hτ_co
      have hτ := Ico_subset_Icc_self hτ_co
      have hsplit : W₁ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x) =
          (W₀ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x)) + (W₁ τ (Ψ₁ τ x) - W₀ τ (Ψ₁ τ x)) := by abel
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv (hW₀_cd τ hτ) (j := 0)
          (fun y hy => hW₀_bd τ hτ y hy 1 le_rfl (by omega))
          (hΨ₁_ode x hx τ hτ).1 (hΨ₀_ode x hx τ hτ).1
        have h0eq : ‖iteratedFDeriv ℝ 0 (W₀ τ) (Ψ₁ τ x) - iteratedFDeriv ℝ 0 (W₀ τ) (Ψ₀ τ x)‖ =
            ‖W₀ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x)‖ := by
          have heq : iteratedFDeriv ℝ 0 (W₀ τ) (Ψ₁ τ x) - iteratedFDeriv ℝ 0 (W₀ τ) (Ψ₀ τ x) =
              (continuousMultilinearCurryFin0 ℝ E E).symm (W₀ τ (Ψ₁ τ x) - W₀ τ (Ψ₀ τ x)) := by
            ext v; simp [iteratedFDeriv_zero_apply]
          rw [heq, LinearIsometryEquiv.norm_map]
        rwa [h0eq] at hmvt
      · have h1 := hdiff_W τ hτ (Ψ₁ τ x) (hΨ₁_ode x hx τ hτ).1 0 (Nat.zero_le K)
        rwa [norm_iteratedFDeriv_zero] at h1
    have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv h0 hbd t ht
    rw [sub_zero] at hgron
    have hmono : gronwallBound 0 B ε t ≤ gronwallBound 0 B ε T :=
      gronwallBound_mono_right' le_rfl hB hε ht.2
    have hsc : gronwallBound 0 B ε T = gronwallBound 0 B 1 T * ε := by
      by_cases hB0 : B = 0
      · subst hB0; simp [gronwallBound]; ring
      · simp [gronwallBound, hB0]; ring
    exact (hgron.trans hmono).trans_eq hsc
  | succ m ihm =>
    intro hm
    obtain ⟨C_prev, hC_prev_nn, hC_prev_bd⟩ := ihm (by omega)
    let k := m + 1
    let Δ_c : ℝ := ∑ l ∈ Finset.range k, C_prev l
    have hΔ_c_nn : 0 ≤ Δ_c := Finset.sum_nonneg fun l _ => hC_prev_nn l
    let c_inhom : ℝ := (Nat.factorial k : ℝ) * D ^ k +
      (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1) + 1) * B * D ^ k) * Δ_c
    have hc_inhom_nn : 0 ≤ c_inhom := by positivity
    let C_k : ℝ := gronwallBound 0 B c_inhom T
    have hC_k_nn : 0 ≤ C_k := gronwallBound_nonneg' le_rfl hB hc_inhom_nn hT
    refine ⟨fun i => if i ≤ m then C_prev i else C_k,
      fun i => by dsimp only; split_ifs; exact hC_prev_nn i; exact hC_k_nn,
      fun {E} _ _ {W_dom U} hW_open hW_conv hU {τ' T'} hτ' hT' {W₀ W₁ ε} hε
        hW₀_cd hW₁_cd hW₀_bd hW₁_bd hdiff_W {Ψ₀ Ψ₁} hΨ₀_cd hΨ₁_cd hΨ₀0 hΨ₁0 hΨ₀_ode hΨ₁_ode
        i hi t ht x hx => ?_⟩
    dsimp only
    split_ifs with him
    · exact hC_prev_bd hW_open hW_conv hU hτ' hT' hε hW₀_cd hW₁_cd hW₀_bd hW₁_bd hdiff_W
        hΨ₀_cd hΨ₁_cd hΨ₀0 hΨ₁0 hΨ₀_ode hΨ₁_ode i him t ht x hx
    · have hik : i = k := by omega
      subst hik
      have hΨ₀_M := hM₀_bd hW_open hU hτ' hT' hW₀_cd
        (fun τ hτ y hy j hj1 hjK => hW₀_bd τ hτ y hy j hj1 (by omega)) hΨ₀_cd hΨ₀0 hΨ₀_ode
      have hΨ₁_M := hM₁_bd hW_open hU hτ' hT' hW₁_cd hW₁_bd hΨ₁_cd hΨ₁0 hΨ₁_ode
      exact flow_iteratedFDeriv_diff_step hW_open hW_conv hU hT hB hD_ge1 hΔ_c_nn hε hτ' hT'
        (by omega : 1 ≤ k) hW₀_cd hW₁_cd
        (fun τ hτ y hy j hj1 hjk => hW₀_bd τ hτ y hy j hj1 (by omega))
        (fun τ hτ y hy j hjk => hdiff_W τ hτ y hy j (by omega))
        hΨ₀_cd hΨ₁_cd hΨ₀0 hΨ₁0 hΨ₀_ode hΨ₁_ode
        (fun τ hτ y hy l hl1 hlk => by
          have hle0 : M₀ l ≤ D := by
            have h1 := Finset.single_le_sum (f := fun j => max (M₀ j) (M₁ j))
              (fun j _ => le_trans (by linarith [hM₀_ge1 j]) (le_max_left _ _))
              (Finset.mem_range.mpr (by omega : l < K + 1))
            dsimp only [D]; linarith [le_max_left (M₀ l) (M₁ l)]
          have hle1 : M₁ l ≤ D := by
            have h1 := Finset.single_le_sum (f := fun j => max (M₀ j) (M₁ j))
              (fun j _ => le_trans (by linarith [hM₀_ge1 j]) (le_max_left _ _))
              (Finset.mem_range.mpr (by omega : l < K + 1))
            dsimp only [D]; linarith [le_max_right (M₀ l) (M₁ l)]
          exact ⟨(hΨ₀_M l hl1 (by omega) τ hτ y hy).trans hle0,
            (hΨ₁_M l hl1 (by omega) τ hτ y hy).trans hle1⟩)
        (fun l hlk τ hτ y hy => by
          have h1 := hC_prev_bd hW_open hW_conv hU hτ' hT' hε hW₀_cd hW₁_cd hW₀_bd hW₁_bd hdiff_W
            hΨ₀_cd hΨ₁_cd hΨ₀0 hΨ₁0 hΨ₀_ode hΨ₁_ode l (by omega) τ hτ y hy
          have hle : C_prev l ≤ Δ_c :=
            Finset.single_le_sum (fun j _ => hC_prev_nn j) (Finset.mem_range.mpr hlk)
          exact h1.trans (mul_le_mul_of_nonneg_right hle hε))
        ht hx

/-! ### Helper norm lemmas for products, projections, linear maps, and translations -/

/-- Helper: first projection of `HasDerivAt` into a product. -/
lemma hasDerivAt_fst {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {γ : ℝ → F₁ × F₂} {v : F₁ × F₂} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun τ => (γ τ).1) v.1 t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.fst ℝ F₁ F₂).hasFDerivAt.comp_hasDerivAt t h

/-- Helper: second projection of `HasDerivAt` into a product. -/
lemma hasDerivAt_snd {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {γ : ℝ → F₁ × F₂} {v : F₁ × F₂} {t : ℝ} (h : HasDerivAt γ v t) :
    HasDerivAt (fun τ => (γ τ).2) v.2 t := by
  simpa [Function.comp_def] using (ContinuousLinearMap.snd ℝ F₁ F₂).hasFDerivAt.comp_hasDerivAt t h

/-- Helper: product of two `HasDerivAt`s (returning `HasDerivAt` cleanly). -/
lemma hasDerivAt_prodMk {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {γ₁ : ℝ → F₁} {γ₂ : ℝ → F₂} {v₁ : F₁} {v₂ : F₂} {t : ℝ}
    (h₁ : HasDerivAt γ₁ v₁ t) (h₂ : HasDerivAt γ₂ v₂ t) :
    HasDerivAt (fun τ => (γ₁ τ, γ₂ τ)) (v₁, v₂) t :=
  h₁.prodMk h₂

/-- Helper: a real function with zero derivative on `[0, T]` is constant on `[0, T]`. -/
lemma eq_zero_of_hasDerivAt_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivAt f 0 t) : ∀ t ∈ Icc 0 T, f t = f 0 := fun t ht => by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc 0 T)
    (fun s hs => (hd s hs).differentiableAt)
    (fun s hs => by rw [(hd s hs).deriv, norm_zero])
    (convex_Icc 0 T) (left_mem_Icc.mpr hT) ht
  rw [zero_mul] at hmvt
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hmvt)

lemma norm_iteratedFDeriv_fst_le {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : E → F₁ × F₂} {x : E} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => (f y).1) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  have h1 := (ContinuousLinearMap.fst ℝ F₁ F₂).norm_iteratedFDeriv_comp_left
    (hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)) (x := x) le_rfl
  have hfst : ‖ContinuousLinearMap.fst ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_left _ _
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hfst)

lemma norm_iteratedFDeriv_snd_le {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : E → F₁ × F₂} {x : E} (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => (f y).2) x‖ ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  have h1 := (ContinuousLinearMap.snd ℝ F₁ F₂).norm_iteratedFDeriv_comp_left
    (hf.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)) (x := x) le_rfl
  have hsnd : ‖ContinuousLinearMap.snd ℝ F₁ F₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_right _ _
  exact h1.trans (mul_le_of_le_one_left (norm_nonneg _) hsnd)

lemma norm_iteratedFDeriv_prodMk_le {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f₁ : E → F₁} {f₂ : E → F₂} {x : E}
    (hf₁ : ContDiffAt ℝ ∞ f₁ x) (hf₂ : ContDiffAt ℝ ∞ f₂ x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x‖ ≤
      max ‖iteratedFDeriv ℝ k f₁ x‖ ‖iteratedFDeriv ℝ k f₂ x‖ := by
  have hprod : ContDiffAt ℝ ∞ (fun y => (f₁ y, f₂ y)) x := hf₁.prodMk hf₂
  have h1 : (ContinuousLinearMap.fst ℝ F₁ F₂).compContinuousMultilinearMap
      (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x) = iteratedFDeriv ℝ k f₁ x :=
    ((ContinuousLinearMap.fst ℝ F₁ F₂).iteratedFDeriv_comp_left (i := k)
      (hprod.of_le (by simp)) le_rfl).symm
  have h2 : (ContinuousLinearMap.snd ℝ F₁ F₂).compContinuousMultilinearMap
      (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x) = iteratedFDeriv ℝ k f₂ x :=
    ((ContinuousLinearMap.snd ℝ F₁ F₂).iteratedFDeriv_comp_left (i := k)
      (hprod.of_le (by simp)) le_rfl).symm
  refine ContinuousMultilinearMap.opNorm_le_bound (le_trans (norm_nonneg _) (le_max_left _ _)) fun v => ?_
  rw [Prod.norm_def]
  have hv1 : (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x v).1 = iteratedFDeriv ℝ k f₁ x v :=
    congrFun (congrArg DFunLike.coe h1) v
  have hv2 : (iteratedFDeriv ℝ k (fun y => (f₁ y, f₂ y)) x v).2 = iteratedFDeriv ℝ k f₂ x v :=
    congrFun (congrArg DFunLike.coe h2) v
  rw [hv1, hv2]
  refine max_le ?_ ?_
  · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  · exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

lemma norm_iteratedFDeriv_comp_clm_le {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) {g : E₂ → F} {W : Set E₂} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {x : E₁} (hx : L x ∈ W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k g (L x)‖ := by
  have heq : ∀ j : ℕ, ∀ y : E₁, L y ∈ W →
      iteratedFDeriv ℝ j (g ∘ L) y = (iteratedFDeriv ℝ j g (L y)).compContinuousLinearMap (fun _ => L) := by
    intro j
    induction j with
    | zero => intro y _; ext v; simp [iteratedFDeriv_zero_apply]
    | succ j ihj =>
      intro y hy
      have hev : iteratedFDeriv ℝ j (g ∘ L) =ᶠ[𝓝 y]
          fun z => (iteratedFDeriv ℝ j g (L z)).compContinuousLinearMap (fun _ => L) := by
        filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hy)] with z hz
        exact ihj z hz
      have hfd_g : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (L y) :=
        ((contDiffOn_iteratedFDeriv_of_isOpen hW hg j).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
      let M_comp : (E₂ [×j]→L[ℝ] F) →L[ℝ] (E₁ [×j]→L[ℝ] F) :=
        LinearMap.mkContinuous
          { toFun := fun T => T.compContinuousLinearMap (fun _ => L)
            map_add' := fun T₁ T₂ => by ext v; simp
            map_smul' := fun r T => by ext v; simp }
          (‖L‖ ^ j) fun T => by
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hfd_comp : HasFDerivAt (fun z => M_comp (iteratedFDeriv ℝ j g (L z)))
          (M_comp.comp ((fderiv ℝ (iteratedFDeriv ℝ j g) (L y)).comp L)) y :=
        M_comp.hasFDerivAt.comp y (hfd_g.hasFDerivAt.comp y L.hasFDerivAt)
      ext v
      rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq]
      have hfd_eq : fderiv ℝ (fun z => (iteratedFDeriv ℝ j g (L z)).compContinuousLinearMap (fun _ => L)) y =
          M_comp.comp ((fderiv ℝ (iteratedFDeriv ℝ j g) (L y)).comp L) := hfd_comp.fderiv
      rw [hfd_eq]
      simp only [M_comp, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_succ_apply_left]
      rfl
  rw [heq k x hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _i : Fin k, ‖L‖) ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg L) hL
  exact mul_le_of_le_one_right (norm_nonneg _) hprod

lemma iteratedFDeriv_ge_two_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {k : ℕ} (hk : 2 ≤ k) (x : E) :
    iteratedFDeriv ℝ k L x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : iteratedFDeriv ℝ 1 L = fun _ => (continuousMultilinearCurryFin1 ℝ E F).symm L := by
    ext y v; simp [iteratedFDeriv_one_apply]
  have h2 : iteratedFDeriv ℝ 2 L = 0 := by
    funext y; ext v
    rw [iteratedFDeriv_succ_apply_left (n := 1), h1, fderiv_const_apply]; simp
  have hge2 : ∀ r : ℕ, iteratedFDeriv ℝ (r + 2) L = 0 := by
    intro r
    induction r with
    | zero => exact h2
    | succ r ihr =>
      funext y; ext v
      rw [iteratedFDeriv_succ_apply_left (n := r + 2), ihr]
      have hf0 : fderiv ℝ (0 : E → E [×(r + 2)]→L[ℝ] F) y = 0 := fderiv_const_apply 0
      rw [hf0]; simp
  exact congrFun (hge2 m) x

lemma norm_iteratedFDeriv_comp_add_right {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (c x : E) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => g (y + c)) x‖ = ‖iteratedFDeriv ℝ k g (x + c)‖ := by
  have heq : iteratedFDeriv ℝ k (fun y => g (y + c)) x = iteratedFDeriv ℝ k g (x + c) := by
    induction k generalizing x with
    | zero => ext v; simp [iteratedFDeriv_zero_apply]
    | succ k ihk =>
      ext v
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left]
      have hfun : iteratedFDeriv ℝ k (fun y => g (y + c)) = fun y => iteratedFDeriv ℝ k g (y + c) :=
        funext ihk
      rw [hfun, fderiv_comp_add_right]
  rw [heq]

/-! ### 3. Part A (`§2c The return`): Autonomous Radial Flow & Full `2π`-Return Map Perturbation Bounds -/

/-- Forward uniqueness of ODE solutions on `[0, T]` inside a convex open set `W` with bounded `fderiv`. -/
lemma ode_unique_Icc_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} {W : Set E} (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hV : ContDiffOn ℝ ∞ V W) {L T : ℝ} (_hL : 0 ≤ L) (_hT : 0 ≤ T)
    (hV_lip : ∀ y ∈ W, ‖iteratedFDeriv ℝ 1 V y‖ ≤ L)
    {γ₁ γ₂ : ℝ → E}
    (h1_mem : ∀ t ∈ Icc 0 T, γ₁ t ∈ W) (h2_mem : ∀ t ∈ Icc 0 T, γ₂ t ∈ W)
    (h1_ode : ∀ t ∈ Icc 0 T, HasDerivAt γ₁ (V (γ₁ t)) t)
    (h2_ode : ∀ t ∈ Icc 0 T, HasDerivAt γ₂ (V (γ₂ t)) t)
    (h0 : γ₁ 0 = γ₂ 0) :
    ∀ t ∈ Icc 0 T, γ₁ t = γ₂ t := by
  have hc1 : ContinuousOn γ₁ (Icc 0 T) := fun t ht => (h1_ode t ht).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn γ₂ (Icc 0 T) := fun t ht => (h2_ode t ht).continuousAt.continuousWithinAt
  intro t ht
  have hle := norm_le_gronwallBound_of_norm_deriv_right_le (hc1.sub hc2)
    (fun s hs => ((h1_ode s (Ico_subset_Icc_self hs)).sub (h2_ode s (Ico_subset_Icc_self hs))).hasDerivWithinAt)
    (by change ‖γ₁ 0 - γ₂ 0‖ ≤ 0; rw [h0, sub_self, norm_zero])
    (fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      rw [add_zero]
      have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW_open hW_conv hV (j := 0)
        hV_lip (h1_mem s hs') (h2_mem s hs')
      have h0eq : ‖iteratedFDeriv ℝ 0 V (γ₁ s) - iteratedFDeriv ℝ 0 V (γ₂ s)‖ = ‖V (γ₁ s) - V (γ₂ s)‖ := by
        have heq : iteratedFDeriv ℝ 0 V (γ₁ s) - iteratedFDeriv ℝ 0 V (γ₂ s) =
            (continuousMultilinearCurryFin0 ℝ E E).symm (V (γ₁ s) - V (γ₂ s)) := by
          ext v; simp [iteratedFDeriv_zero_apply]
        rw [heq, LinearIsometryEquiv.norm_map]
      rwa [h0eq] at hmvt)
    t ht
  simp only [gronwallBound_ε0, zero_mul] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- First-exit-time barrier helper: if `f : ℝ → ℝ` is continuous on `[0, T]`, starts in
`(s₀ - r₁, s₀ + r₁)`, and satisfies `|f'(t)| ≤ M` whenever `f(t) ∈ [s₀ - r₂, s₀ + r₂]` with
`r₁ + M * T < r₂`, then `f(t) ∈ [s₀ - r₂, s₀ + r₂]` for ALL `t ∈ [0, T]`! -/
private lemma stay_in_interval_of_deriv_bound {f : ℝ → ℝ} {s₀ r₁ r₂ M T : ℝ}
    (hT : 0 ≤ T) (hM : 0 ≤ M) (hgap : r₁ + M * T < r₂)
    (h0 : |f 0 - s₀| ≤ r₁)
    (hdiff : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f t)
    (hbd : ∀ t ∈ Icc 0 T, |f t - s₀| ≤ r₂ → |deriv f t| ≤ M) :
    ∀ t ∈ Icc 0 T, |f t - s₀| ≤ r₁ + M * t := by
  have hcont : ContinuousOn f (Icc 0 T) := fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hstay : ∀ t ∈ Icc 0 T, |f t - s₀| < r₂ := by
    by_contra hnot
    push Not at hnot
    let A : Set ℝ := {t ∈ Icc 0 T | r₂ ≤ |f t - s₀|}
    have hAne : A.Nonempty := hnot
    have hAbd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
    set t₀ := sInf A
    have ht₀_mem : t₀ ∈ Icc 0 T :=
      ⟨le_csInf hAne fun t ht => ht.1.1, let ⟨t, ht⟩ := hAne; (csInf_le hAbd ht).trans ht.1.2⟩
    have hA_closed : IsClosed A :=
      ((hcont.sub continuousOn_const).abs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have ht₀_A : t₀ ∈ A := by
      have hcl : t₀ ∈ closure A := csInf_mem_closure hAne hAbd
      rwa [hA_closed.closure_eq] at hcl
    have hle_on : ∀ t ∈ Icc 0 t₀, |f t - s₀| ≤ r₂ := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · -- By continuity from the left, or wait: we only need |deriv f| ≤ M on Ioo 0 t₀!
        have ht₀_pos : 0 < t₀ := by
          by_contra hle0
          have heq0 : t₀ = 0 := le_antisymm (le_of_not_gt hle0) ht₀_mem.1
          rw [heq0] at ht₀_A
          have : 0 ≤ M * T := mul_nonneg hM hT
          linarith [ht₀_A.2, h0, hgap]
        have hcont_t0 : ContinuousAt (fun s => |f s - s₀|) t₀ :=
          ((hdiff t₀ ht₀_mem).continuousAt.sub continuousAt_const).abs
        have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * t₀) atTop (nhds t₀) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
            refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
            simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).mul_const t₀
        refine le_of_tendsto (hcont_t0.tendsto.comp htend) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
        have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hpos2]; linarith
        have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
        have hlt_t0 : (1 - 1 / ((n : ℝ) + 2)) * t₀ < t₀ := by nlinarith
        have hge0 : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * t₀ := by nlinarith
        have hnotA : (1 - 1 / ((n : ℝ) + 2)) * t₀ ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) hlt_t0
        simp only [A, mem_ofPred_eq, not_and, not_le] at hnotA
        exact (hnotA ⟨hge0, le_trans hlt_t0.le ht₀_mem.2⟩).le
      · have hnotA : t ∉ A := fun h => not_lt_of_ge (csInf_le hAbd h) hlt
        simp only [A, mem_ofPred_eq, not_and, not_le] at hnotA
        exact (hnotA ⟨ht.1, le_trans ht.2 ht₀_mem.2⟩).le
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc 0 t₀)
      (fun t ht => hdiff t ⟨ht.1, le_trans ht.2 ht₀_mem.2⟩)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact hbd t ⟨ht.1, le_trans ht.2 ht₀_mem.2⟩ (hle_on t ht))
      (convex_Icc 0 t₀) (left_mem_Icc.mpr ht₀_mem.1) (right_mem_Icc.mpr ht₀_mem.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₀_mem.1] at hmvt
    have htri := abs_sub_le (f t₀) (f 0) s₀
    have hMT : M * t₀ ≤ M * T := mul_le_mul_of_nonneg_left ht₀_mem.2 hM
    linarith [ht₀_A.2]
  intro t ht
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc 0 t)
    (fun s hs => hdiff s ⟨hs.1, le_trans hs.2 ht.2⟩)
    (fun s hs => by
      rw [Real.norm_eq_abs]
      exact hbd s ⟨hs.1, le_trans hs.2 ht.2⟩ (hstay s ⟨hs.1, le_trans hs.2 ht.2⟩).le)
    (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
  have htri := abs_sub_le (f t) (f 0) s₀
  linarith

/-- **Part A.1 — Autonomous Radial Flow (`autonomous_return_flow`):**
For any order `K ≥ 1` and constant `C_B ≥ 1`, there exist universal constants `C_F > 0, C_Ω > 0`
(independent of `ω₀, μ, η, s₀, c₀, δ, δ_c`!) such that for any autonomous `Bφ, Bs` `C^∞` on
`U_s ×ˢ U_c` with `C^{K+1}` bounds `C_B * η^2, C_B * μ` and `2π * (C_B * μ) < δ / 2`:
1. The autonomous radial flow `s_aut(θ; s, c)` solving `s_aut' = Bs(s_aut, c)`, `s_aut 0 = s`
   exists, is jointly `C^∞` on `Ioo (-τ) (2π + τ) ×ˢ (U_s' ×ˢ U_c')`, and satisfies
   `|s_aut θ s c - s| ≤ 2π * C_B * μ` on `[0, 2π]`.
2. Setting `F_aut s c := (s_aut (2π) s c - s) / μ` and
   `Ω_aut s c := 2π * ω₀ + ∫ θ in 0..2π, (s_aut θ s c + Bφ (s_aut θ s c) c)`:
   both are `C^∞` on `U_s' ×ˢ U_c'`, and for all `k ≤ K` and `p ∈ U_s' ×ˢ U_c'`:
   - `‖iteratedFDeriv ℝ k (fun q => F_aut q.1 q.2 - 2π * Bs q.1 q.2 / μ) p‖ ≤ C_F * μ`,
   - `‖iteratedFDeriv ℝ k (fun q => Ω_aut q.1 q.2 - 2π * (ω₀ + q.1)) p‖ ≤ C_Ω * (μ + η ^ 2)`! -/
theorem autonomous_return_flow (K : ℕ) (hK : 1 ≤ K) {C_B : ℝ} (hCB : 1 ≤ C_B) :
    ∃ C_F > (0 : ℝ), ∃ C_Ω > (0 : ℝ),
      ∀ {s₀ c₀ δ δ_c μ η ω₀ : ℝ},
        0 < δ → 0 < δ_c → 0 < μ → μ ≤ η → η ≤ 1 →
        ∀ {Bφ Bs : ℝ → ℝ → ℝ},
          let U_s := Ioo (s₀ - 2 * δ) (s₀ + 2 * δ)
          let U_c := Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)
          let U_s' := Ioo (s₀ - 5 * δ / 4) (s₀ + 5 * δ / 4)
          let U_c' := Ioo (c₀ - 3 * δ_c / 2) (c₀ + 3 * δ_c / 2)
          ContDiffOn ℝ ∞ (Function.uncurry Bφ) (U_s ×ˢ U_c) →
          ContDiffOn ℝ ∞ (Function.uncurry Bs) (U_s ×ˢ U_c) →
          (∀ k ≤ K + 1, ∀ p ∈ U_s ×ˢ U_c,
            ‖iteratedFDeriv ℝ k (Function.uncurry Bφ) p‖ ≤ C_B * η ^ 2 ∧
            ‖iteratedFDeriv ℝ k (Function.uncurry Bs) p‖ ≤ C_B * μ) →
          2 * Real.pi * (C_B * μ) < δ / 2 →
          ∃ τ > (0 : ℝ), ∃ s_aut : ℝ → ℝ → ℝ → ℝ,
            let F_aut : ℝ → ℝ → ℝ := fun s c => (s_aut (2 * Real.pi) s c - s) / μ
            let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
              2 * Real.pi * ω₀ + ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_aut θ s c + Bφ (s_aut θ s c) c)
            (∀ s ∈ U_s', ∀ c ∈ U_c', s_aut 0 s c = s) ∧
            (∀ s ∈ U_s', ∀ c ∈ U_c', ∀ θ ∈ Icc 0 (2 * Real.pi),
              s_aut θ s c ∈ U_s ∧ HasDerivAt (fun t => s_aut t s c) (Bs (s_aut θ s c) c) θ) ∧
            ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_aut p.1 p.2.1 p.2.2)
              (Ioo (-τ) (2 * Real.pi + τ) ×ˢ (U_s' ×ˢ U_c')) ∧
            ContDiffOn ℝ ∞ (Function.uncurry F_aut) (U_s' ×ˢ U_c') ∧
            ContDiffOn ℝ ∞ (Function.uncurry Ω_aut) (U_s' ×ˢ U_c') ∧
            (∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ U_s', ∀ c ∈ U_c',
              |s_aut θ s c - s| ≤ 2 * Real.pi * C_B * μ) ∧
            (∀ k ≤ K, ∀ p ∈ U_s' ×ˢ U_c',
              ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * Bs q.1 q.2 / μ) p‖ ≤
                C_F * μ) ∧
            (∀ k ≤ K, ∀ p ∈ U_s' ×ˢ U_c',
              ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (ω₀ + q.1)) p‖ ≤
                C_Ω * (μ + η ^ 2)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Obtain universal flow constants BEFORE quantifying over parameters!
  obtain ⟨M_aut, hM_aut_ge1, hM_aut_bd⟩ := flow_iteratedFDeriv_bound.{0} K h2pi_pos.le (by positivity : (0 : ℝ) ≤ C_B)
  obtain ⟨C_s_diff, hCs_nn, hCs_bd⟩ := flow_iteratedFDeriv_diff_bound.{0} K h2pi_pos.le le_rfl (by positivity : (0 : ℝ) ≤ C_B)
  obtain ⟨C_Ω_diff, hCΩ_nn, hCΩ_bd⟩ :=
    flow_iteratedFDeriv_diff_bound.{0} K h2pi_pos.le zero_le_one (by positivity : (0 : ℝ) ≤ 1 + 2 * C_B)
  let D_aut : ℝ := (∑ l ∈ Finset.range (K + 1), M_aut l) + 1
  have hD_aut_ge1 : 1 ≤ D_aut := by
    have : 0 ≤ ∑ l ∈ Finset.range (K + 1), M_aut l := Finset.sum_nonneg fun l _ => by linarith [hM_aut_ge1 l]
    linarith
  let Δ_s : ℝ := (∑ l ∈ Finset.range (K + 1), C_s_diff l) + 1
  have hΔ_s_pos : 0 < Δ_s := by
    have : 0 ≤ ∑ l ∈ Finset.range (K + 1), C_s_diff l := Finset.sum_nonneg fun l _ => hCs_nn l
    linarith
  let C_F_raw : ℝ := ∑ k ∈ Finset.range (K + 1),
    (2 * Real.pi) * (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * C_B * D_aut ^ k * (Δ_s * C_B))
  let C_F : ℝ := C_F_raw + 1
  have hCF_pos : 0 < C_F := by
    have : 0 ≤ C_F_raw := Finset.sum_nonneg fun k _ => by positivity
    linarith
  let C_Ω : ℝ := (∑ k ∈ Finset.range (K + 1), C_Ω_diff k) * C_B + 1
  have hCΩ_pos : 0 < C_Ω := by
    have : 0 ≤ ∑ k ∈ Finset.range (K + 1), C_Ω_diff k := Finset.sum_nonneg fun k _ => hCΩ_nn k
    positivity
  refine ⟨C_F, hCF_pos, C_Ω, hCΩ_pos, ?_⟩
  intro s₀ c₀ δ δ_c μ η ω₀ hδ hδc hμ hμη hη1 Bφ Bs U_s U_c U_s' U_c'
    hBφ_cd hBs_cd hB_bd hsmall
  have hμ1 : μ ≤ 1 := hμη.trans hη1
  have hη2_le1 : η ^ 2 ≤ 1 := by nlinarith [hμ, hμη, hη1]
  -- 1. Build the 2D autonomous radial flow Φ_aut on (s, c) ∈ U_s ×ˢ U_c!
  let V₂ : ℝ × ℝ → ℝ × ℝ := fun p => (Bs p.1 p.2, 0)
  have hW₂_open : IsOpen (U_s ×ˢ U_c) := isOpen_Ioo.prod isOpen_Ioo
  have hW₂_conv : Convex ℝ (U_s ×ˢ U_c) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hV₂_cd : ContDiffOn ℝ ∞ V₂ (U_s ×ˢ U_c) := hBs_cd.prodMk contDiffOn_const
  let K₂ : Set (ℝ × ℝ) := Icc (s₀ - 7 * δ / 4) (s₀ + 7 * δ / 4) ×ˢ Icc (c₀ - 7 * δ_c / 4) (c₀ + 7 * δ_c / 4)
  have hK₂_comp : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
  have hK₂_sub : K₂ ⊆ U_s ×ˢ U_c := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hU'_open : IsOpen (U_s' ×ˢ U_c') := isOpen_Ioo.prod isOpen_Ioo
  have hU'_sub : U_s' ×ˢ U_c' ⊆ K₂ := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hstay₂ : ∀ p ∈ U_s' ×ˢ U_c', ∀ t₁ ∈ Icc 0 (2 * Real.pi), ∀ γ : ℝ → ℝ × ℝ,
      γ 0 = p → (∀ t ∈ Icc 0 t₁, γ t ∈ U_s ×ˢ U_c ∧ HasDerivAt γ (V₂ (γ t)) t) → γ t₁ ∈ K₂ := by
    intro p hp t₁ ht₁ γ hγ0 hγ_ode
    have hc_const : ∀ t ∈ Icc 0 t₁, (γ t).2 = p.2 := by
      intro t ht
      have h0 := eq_zero_of_hasDerivAt_zero ht₁.1 (fun s hs => hasDerivAt_snd (hγ_ode s hs).2) t ht
      rwa [hγ0] at h0
    have hgap1 : 5 * δ / 4 + C_B * μ * t₁ < 7 * δ / 4 := by
      have h1 : C_B * μ * t₁ ≤ C_B * μ * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht₁.2 (by positivity)
      linarith [hsmall]
    have hs_bd := stay_in_interval_of_deriv_bound (f := fun t => (γ t).1) (s₀ := s₀)
      (r₁ := 5 * δ / 4) (r₂ := 7 * δ / 4) (M := C_B * μ) (T := t₁)
      ht₁.1 (by positivity) hgap1
      (by rw [hγ0, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2])
      (fun t ht => (hasDerivAt_fst (hγ_ode t ht).2).differentiableAt)
      (fun t ht _ => by
        rw [(hasDerivAt_fst (hγ_ode t ht).2).deriv]
        have h0 := (hB_bd 0 (Nat.zero_le _) (γ t) (hγ_ode t ht).1).2
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0)
      t₁ (right_mem_Icc.mpr ht₁.1)
    refine ⟨abs_le.mp (hs_bd.trans hgap1.le) |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, ?_⟩
    rw [hc_const t₁ (right_mem_Icc.mpr ht₁.1)]
    exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨τ₂, hτ₂, Φ_aut, hΦ₂_0, hΦ₂_ode, hΦ₂_cd⟩ :=
    exists_forward_flow_smooth hW₂_open hV₂_cd hK₂_comp hK₂_sub hU'_open hU'_sub h2pi_pos hstay₂
  -- Show (Φ_aut θ (s, c)).2 = c on [0, 2π]
  have hΦ₂_snd : ∀ p ∈ U_s' ×ˢ U_c', ∀ θ ∈ Icc 0 (2 * Real.pi), (Φ_aut θ p).2 = p.2 := by
    intro p hp θ hθ
    have h0 := eq_zero_of_hasDerivAt_zero h2pi_pos.le
      (fun t ht => hasDerivAt_snd (hΦ₂_ode p hp t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).2) θ hθ
    rwa [hΦ₂_0 p hp] at h0
  -- 2. Build the 3D autonomous flow Ψ_aut on (x̃, s, c) solving (s + Bφ(s, c), Bs(s, c), 0)
  --    to get C^∞ smoothness and C^K bounds on Ω_aut without differentiating under the integral!
  let V₃ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.2.1 + Bφ q.2.1 q.2.2, Bs q.2.1 q.2.2, 0)
  let W₃ : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ (U_s ×ˢ U_c)
  have hW₃_open : IsOpen W₃ := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hW₂_open
  have hW₃_conv : Convex ℝ W₃ := convex_univ.prod hW₂_conv
  have hV₃_cd : ContDiffOn ℝ ∞ V₃ W₃ := by
    have hproj : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2) W₃ := contDiffOn_snd
    have hBφ3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Bφ q.2.1 q.2.2) W₃ :=
      hBφ_cd.comp hproj fun _ hq => hq.2
    have hBs3 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Bs q.2.1 q.2.2) W₃ :=
      hBs_cd.comp hproj fun _ hq => hq.2
    exact (((contDiffOn_fst (s := Set.univ)).comp hproj fun _ _ => trivial).add hBφ3).prodMk
      (hBs3.prodMk contDiffOn_const)
  let M_x : ℝ := 2 * Real.pi * (|s₀| + 2 * δ + C_B) + 1
  have hMx_pos : 0 < M_x := by dsimp only [M_x]; positivity
  let K₃ : Set (ℝ × ℝ × ℝ) := Icc (-1 - M_x) (1 + M_x) ×ˢ K₂
  have hK₃_comp : IsCompact K₃ := isCompact_Icc.prod hK₂_comp
  have hK₃_sub : K₃ ⊆ W₃ := fun q hq => ⟨trivial, hK₂_sub hq.2⟩
  let U₃ : Set (ℝ × ℝ × ℝ) := Ioo (-1) 1 ×ˢ (U_s' ×ˢ U_c')
  have hU₃_open : IsOpen U₃ := isOpen_Ioo.prod hU'_open
  have hU₃_sub : U₃ ⊆ K₃ := fun q hq =>
    ⟨⟨by linarith [hq.1.1, hMx_pos], by linarith [hq.1.2, hMx_pos]⟩, hU'_sub hq.2⟩
  have hstay₃ : ∀ q ∈ U₃, ∀ t₁ ∈ Icc 0 (2 * Real.pi), ∀ γ : ℝ → ℝ × ℝ × ℝ,
      γ 0 = q → (∀ t ∈ Icc 0 t₁, γ t ∈ W₃ ∧ HasDerivAt γ (V₃ (γ t)) t) → γ t₁ ∈ K₃ := by
    intro q hq t₁ ht₁ γ hγ0 hγ_ode
    have h2_mem : (γ t₁).2 ∈ K₂ := hstay₂ q.2 hq.2 t₁ ht₁ (fun t => (γ t).2) (by rw [hγ0])
      (fun t ht => ⟨(hγ_ode t ht).1.2, hasDerivAt_snd (hγ_ode t ht).2⟩)
    have hx_bd : |(γ t₁).1 - q.1| ≤ M_x := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => (γ t).1) (s := Icc 0 t₁)
        (C := |s₀| + 2 * δ + C_B)
        (fun t ht => (hasDerivAt_fst (hγ_ode t ht).2).differentiableAt)
        (fun t ht => by
          rw [Real.norm_eq_abs, (hasDerivAt_fst (hγ_ode t ht).2).deriv]
          dsimp only [V₃]
          have hs_in : (γ t).2.1 ∈ U_s := (hγ_ode t ht).1.2.1
          have hB_0 : |Bφ (γ t).2.1 (γ t).2.2| ≤ C_B * η ^ 2 := by
            have := (hB_bd 0 (Nat.zero_le _) (γ t).2 (hγ_ode t ht).1.2).1
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
            exact this
          have hs_abs : |(γ t).2.1| ≤ |s₀| + 2 * δ := by
            rw [abs_le]; constructor <;> linarith [hs_in.1, hs_in.2, neg_abs_le s₀, le_abs_self s₀]
          have htri := abs_add_le (γ t).2.1 (Bφ (γ t).2.1 (γ t).2.2)
          have hCBη : C_B * η ^ 2 ≤ C_B := by nlinarith [hCB, hη2_le1]
          linarith only [htri, hs_abs, hB_0, hCBη])
        (convex_Icc 0 t₁) (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hγ0, sub_zero, abs_of_nonneg ht₁.1] at hmvt
      have hpos : 0 ≤ |s₀| + 2 * δ + C_B := by positivity
      have h1 : (|s₀| + 2 * δ + C_B) * t₁ ≤ (|s₀| + 2 * δ + C_B) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left ht₁.2 hpos
      have h2 : (|s₀| + 2 * δ + C_B) * (2 * Real.pi) ≤ M_x := by dsimp only [M_x]; linarith
      linarith only [hmvt, h1, h2]
    refine ⟨⟨by linarith [(abs_le.mp hx_bd).1, hq.1.1], by linarith [(abs_le.mp hx_bd).2, hq.1.2]⟩, h2_mem⟩
  obtain ⟨τ₃, hτ₃, Ψ_aut, hΨ₃_0, hΨ₃_ode, hΨ₃_cd⟩ :=
    exists_forward_flow_smooth hW₃_open hV₃_cd hK₃_comp hK₃_sub hU₃_open hU₃_sub h2pi_pos hstay₃
  -- Derivative bounds on V₂ and V₃
  have hV₂_bd : ∀ p ∈ U_s ×ˢ U_c, ∀ j, 1 ≤ j → j ≤ K + 1 → ‖iteratedFDeriv ℝ j V₂ p‖ ≤ C_B * μ := by
    intro p hp j hj1 hjK
    have hBs_at : ContDiffAt ℝ ∞ (Function.uncurry Bs) p := hBs_cd.contDiffAt (hW₂_open.mem_nhds hp)
    have h1 := norm_iteratedFDeriv_prodMk_le hBs_at (contDiffAt_const (c := (0 : ℝ))) j
    rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, norm_zero] at h1
    exact h1.trans (max_le (hB_bd j hjK p hp).2 (by positivity))
  have hV₂_bd_CB : ∀ p ∈ U_s ×ˢ U_c, ∀ j, 1 ≤ j → j ≤ K + 1 → ‖iteratedFDeriv ℝ j V₂ p‖ ≤ C_B :=
    fun p hp j hj1 hjK => (hV₂_bd p hp j hj1 hjK).trans (by nlinarith [hCB, hμ1])
  -- Show (Ψ_aut θ (0, s, c)).2 = Φ_aut θ (s, c) by forward ODE uniqueness!
  have hΨ_eq_Φ : ∀ s ∈ U_s', ∀ c ∈ U_c', ∀ θ ∈ Icc 0 (2 * Real.pi),
      (Ψ_aut θ (0, s, c)).2 = Φ_aut θ (s, c) := by
    intro s hs c hc θ hθ
    have h0_in : ((0 : ℝ), s, c) ∈ U₃ := ⟨⟨by norm_num, by norm_num⟩, hs, hc⟩
    exact ode_unique_Icc_zero hW₂_open hW₂_conv hV₂_cd (by positivity) h2pi_pos.le
      (fun p hp => hV₂_bd_CB p hp 1 le_rfl (by omega))
      (fun t ht => (hΨ₃_ode _ h0_in t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩).1.2)
      (fun t ht => (hΦ₂_ode (s, c) ⟨hs, hc⟩ t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).1)
      (fun t ht => hasDerivAt_snd (hΨ₃_ode _ h0_in t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩).2)
      (fun t ht => (hΦ₂_ode (s, c) ⟨hs, hc⟩ t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).2)
      (by rw [hΨ₃_0 _ h0_in, hΦ₂_0 _ ⟨hs, hc⟩]) θ hθ
  -- Define s_aut, F_aut, Ω_aut
  let s_aut : ℝ → ℝ → ℝ → ℝ := fun θ s c => (Φ_aut θ (s, c)).1
  let F_aut : ℝ → ℝ → ℝ := fun s c => (s_aut (2 * Real.pi) s c - s) / μ
  let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
    2 * Real.pi * ω₀ + ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_aut θ s c + Bφ (s_aut θ s c) c)
  -- Express Ω_aut s c = 2π * ω₀ + (Ψ_aut (2π) (0, s, c)).1 via FTC!
  have hΩ_eq_Ψ : ∀ s ∈ U_s', ∀ c ∈ U_c',
      Ω_aut s c = 2 * Real.pi * ω₀ + (Ψ_aut (2 * Real.pi) (0, s, c)).1 := by
    intro s hs c hc
    have h0_in : ((0 : ℝ), s, c) ∈ U₃ := ⟨⟨by norm_num, by norm_num⟩, hs, hc⟩
    have hd : ∀ θ ∈ Icc 0 (2 * Real.pi),
        HasDerivAt (fun t => (Ψ_aut t (0, s, c)).1) (s_aut θ s c + Bφ (s_aut θ s c) c) θ := by
      intro θ hθ
      have h1 := hasDerivAt_fst (hΨ₃_ode _ h0_in θ ⟨by linarith [hθ.1, hτ₃], by linarith [hθ.2, hτ₃]⟩).2
      have heq := hΨ_eq_Φ s hs c hc θ hθ
      have h2 := hΦ₂_snd (s, c) ⟨hs, hc⟩ θ hθ
      simpa only [V₃, s_aut, heq, h2] using h1
    have hcont_int : ContinuousOn (fun θ => s_aut θ s c + Bφ (s_aut θ s c) c) (Icc 0 (2 * Real.pi)) := by
      have hs_c : ContinuousOn (fun θ => Φ_aut θ (s, c)) (Icc 0 (2 * Real.pi)) :=
        fun θ hθ => (hΦ₂_ode (s, c) ⟨hs, hc⟩ θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).2.continuousAt.continuousWithinAt
      have hB_c : ContinuousOn (fun θ => Bφ (s_aut θ s c) c) (Icc 0 (2 * Real.pi)) := by
        refine (hBφ_cd.continuousOn.comp hs_c fun θ hθ =>
          (hΦ₂_ode (s, c) ⟨hs, hc⟩ θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).1).congr
          fun θ hθ => by
            dsimp only [Function.comp_apply, Function.uncurry, s_aut]
            rw [hΦ₂_snd (s, c) ⟨hs, hc⟩ θ hθ]
      exact (continuous_fst.comp_continuousOn hs_c).add hB_c
    have hint : IntervalIntegrable (fun θ => s_aut θ s c + Bφ (s_aut θ s c) c) MeasureTheory.volume 0 (2 * Real.pi) :=
      hcont_int.intervalIntegrable_of_Icc h2pi_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hd θ (by rwa [uIcc_of_le h2pi_pos.le] at hθ)) hint
    have h0val : (Ψ_aut 0 (0, s, c)).1 = 0 := by rw [hΨ₃_0 _ h0_in]
    rw [h0val, sub_zero] at hftc
    dsimp only [Ω_aut]; rw [hftc]
  -- Smoothness of s_aut, F_aut, Ω_aut
  have hs_aut_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_aut p.1 p.2.1 p.2.2)
      (Ioo (-τ₂) (2 * Real.pi + τ₂) ×ˢ (U_s' ×ˢ U_c')) :=
    contDiff_fst.comp_contDiffOn hΦ₂_cd
  have hF_aut_cd : ContDiffOn ℝ ∞ (Function.uncurry F_aut) (U_s' ×ˢ U_c') := by
    have h2pi : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => s_aut (2 * Real.pi) p.1 p.2) (U_s' ×ˢ U_c') :=
      hs_aut_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun p hp => ⟨⟨by linarith, by linarith⟩, hp⟩
    exact (h2pi.sub contDiffOn_fst).div_const μ
  have hΩ_aut_cd : ContDiffOn ℝ ∞ (Function.uncurry Ω_aut) (U_s' ×ˢ U_c') := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 2 * Real.pi * ω₀ + (Ψ_aut (2 * Real.pi) (0, p.1, p.2)).1)
        (U_s' ×ˢ U_c') := by
      have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ((2 * Real.pi : ℝ), ((0 : ℝ), p))) (U_s' ×ˢ U_c') :=
        contDiffOn_const.prodMk (contDiffOn_const.prodMk contDiffOn_id)
      have hcomp := contDiff_fst.comp_contDiffOn (hΨ₃_cd.comp harg fun p hp =>
        ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩, hp⟩)
      exact contDiffOn_const.add hcomp
    exact h1.congr fun p hp => hΩ_eq_Ψ p.1 hp.1 p.2 hp.2
  -- Estimate |s_aut θ s c - s| ≤ 2π C_B μ
  have hs_close : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ s ∈ U_s', ∀ c ∈ U_c',
      |s_aut θ s c - s| ≤ 2 * Real.pi * C_B * μ := by
    intro θ hθ s hs c hc
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => s_aut t s c) (s := Icc 0 (2 * Real.pi))
      (fun t ht => (hasDerivAt_fst (hΦ₂_ode (s, c) ⟨hs, hc⟩ t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).2).differentiableAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, (hasDerivAt_fst (hΦ₂_ode (s, c) ⟨hs, hc⟩ t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).2).deriv]
        have h0 := (hB_bd 0 (Nat.zero_le _) (Φ_aut t (s, c))
          (hΦ₂_ode (s, c) ⟨hs, hc⟩ t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩).1).2
        rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0)
      (convex_Icc 0 (2 * Real.pi)) (left_mem_Icc.mpr h2pi_pos.le) hθ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hθ.1] at hmvt
    have h0s : s_aut 0 s c = s := congrArg Prod.fst (hΦ₂_0 (s, c) ⟨hs, hc⟩)
    rw [h0s] at hmvt
    have hmul : C_B * μ * θ ≤ C_B * μ * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_left hθ.2 (by positivity)
    linarith
  -- C^K bound on F_aut - 2π Bs / μ!
  have hΦ₂_M := hM_aut_bd hW₂_open hU'_open hτ₂ (by linarith : 2 * Real.pi < 2 * Real.pi + τ₂)
    (fun _ _ => hV₂_cd) (fun _ _ p hp j hj1 hjK => hV₂_bd_CB p hp j hj1 (by omega))
    hΦ₂_cd hΦ₂_0 (fun p hp t ht => hΦ₂_ode p hp t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩)
  have hΦ₂_diff := hCs_bd hW₂_open hW₂_conv hU'_open hτ₂ (by linarith : 2 * Real.pi < 2 * Real.pi + τ₂)
    (W₀ := fun _ _ => (0 : ℝ × ℝ)) (W₁ := fun _ => V₂) (ε := C_B * μ) (by positivity)
    (fun _ _ => contDiffOn_const) (fun _ _ => hV₂_cd)
    (fun _ _ _ _ j hj1 _ => by simp [iteratedFDeriv_const_of_ne (by omega : j ≠ 0)])
    (fun _ _ p hp j hj1 hjK => hV₂_bd_CB p hp j hj1 (by omega))
    (fun _ _ p hp j hjK => by
      have hsub : (fun z : ℝ × ℝ => V₂ z - 0) = V₂ := funext fun z => sub_zero _
      rw [hsub]
      have hBs_at : ContDiffAt ℝ ∞ (Function.uncurry Bs) p := hBs_cd.contDiffAt (hW₂_open.mem_nhds hp)
      have h1 := norm_iteratedFDeriv_prodMk_le hBs_at (contDiffAt_const (c := (0 : ℝ))) j
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, Prod.norm_def, norm_zero]
        have h0 := (hB_bd 0 (Nat.zero_le _) p hp).2
        rw [norm_iteratedFDeriv_zero] at h0
        dsimp only [V₂, Function.uncurry] at h0 ⊢
        exact max_le h0 (by positivity)
      | succ j =>
        rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero] at h1
        exact h1.trans (max_le (hB_bd (j + 1) (by omega) p hp).2 (by positivity)))
    (Ψ₀ := fun _ p => p) (Ψ₁ := Φ_aut)
    contDiffOn_snd hΦ₂_cd (fun _ _ => rfl) hΦ₂_0
    (fun p hp t _ => ⟨hK₂_sub (hU'_sub hp), hasDerivAt_const t p⟩)
    (fun p hp t ht => hΦ₂_ode p hp t ⟨by linarith [ht.1, hτ₂], by linarith [ht.2, hτ₂]⟩)
  have hF_bound : ∀ k ≤ K, ∀ p ∈ U_s' ×ˢ U_c',
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * Bs q.1 q.2 / μ) p‖ ≤
        C_F * μ := by
    intro k hk p hp
    let g_err : ℝ → ℝ × ℝ → ℝ := fun θ q => (Φ_aut θ q).1 - q.1 - θ * Bs q.1 q.2
    have hg_cd : ContDiffOn ℝ ∞ (Function.uncurry g_err) (Ioo (-τ₂) (2 * Real.pi + τ₂) ×ˢ (U_s' ×ˢ U_c')) := by
      let S_err := Ioo (-τ₂) (2 * Real.pi + τ₂) ×ˢ (U_s' ×ˢ U_c')
      have h1 : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ => (Φ_aut r.1 r.2).1) S_err :=
        contDiff_fst.comp_contDiffOn hΦ₂_cd
      have h2 : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ => r.2.1) S_err :=
        (contDiffOn_fst (s := Set.univ)).comp (contDiffOn_snd (s := S_err)) fun _ _ => trivial
      have h3 : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ => r.1 * Bs r.2.1 r.2.2) S_err :=
        (contDiffOn_fst (s := S_err)).mul (hBs_cd.comp (contDiffOn_snd (s := S_err)) fun _ hr => hK₂_sub (hU'_sub hr.2))
      exact (h1.sub h2).sub h3
    have hsub_I : Icc 0 (2 * Real.pi) ⊆ Ioo (-τ₂) (2 * Real.pi + τ₂) :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hg_deriv : ∀ θ ∈ Icc 0 (2 * Real.pi),
        HasDerivAt (fun τ => iteratedFDeriv ℝ k (g_err τ) p)
          (iteratedFDeriv ℝ k (fun q => Function.uncurry Bs (Φ_aut θ q) - Function.uncurry Bs q) p) θ := by
      intro θ hθ
      have hd := hasDerivAt_iteratedFDeriv_param isOpen_Ioo hU'_open hg_cd k θ (hsub_I hθ) p hp
      have hev : (fun q => deriv (fun τ => g_err τ q) θ) =ᶠ[𝓝 p]
          fun q => Function.uncurry Bs (Φ_aut θ q) - Function.uncurry Bs q := by
        filter_upwards [hU'_open.mem_nhds hp] with q hq
        have h1 := hasDerivAt_fst (hΦ₂_ode q hq θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).2
        have h2 : HasDerivAt (fun τ => τ * Bs q.1 q.2) (Bs q.1 q.2) θ := by
          simpa using (hasDerivAt_id θ).mul_const (Bs q.1 q.2)
        have h3 : HasDerivAt (fun τ => g_err τ q) (Bs (Φ_aut θ q).1 (Φ_aut θ q).2 - Bs q.1 q.2) θ := by
          convert (h1.sub (hasDerivAt_const θ q.1)).sub h2 using 1
          dsimp only [V₂]; ring
        exact h3.deriv
      rwa [eventuallyEq_iteratedFDeriv hev k] at hd
    have h0_zero : iteratedFDeriv ℝ k (g_err 0) p = 0 := by
      have hev0 : g_err 0 =ᶠ[𝓝 p] (fun _ : ℝ × ℝ => (0 : ℝ)) := by
        filter_upwards [hU'_open.mem_nhds hp] with q hq
        simp [g_err, hΦ₂_0 q hq]
      rw [eventuallyEq_iteratedFDeriv hev0 k]
      cases k with
      | zero => ext v; simp
      | succ k' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
    have hderiv_bd : ∀ θ ∈ Icc 0 (2 * Real.pi),
        ‖iteratedFDeriv ℝ k (fun q => Function.uncurry Bs (Φ_aut θ q) - Function.uncurry Bs q) p‖ ≤
          (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * C_B * D_aut ^ k * (Δ_s * C_B)) * μ ^ 2 := by
      intro θ hθ
      have hΦθ_at : ContDiffAt ℝ ∞ (Φ_aut θ) p :=
        (hΦ₂_cd.comp (contDiffOn_const.prodMk contDiffOn_id) fun q hq => ⟨hsub_I hθ, hq⟩).contDiffAt
          (hU'_open.mem_nhds hp)
      have h1 := norm_iteratedFDeriv_comp_sub_comp_le hW₂_open hW₂_conv hBs_cd
        contDiffAt_id hΦθ_at (hK₂_sub (hU'_sub hp))
        (hΦ₂_ode p hp θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).1
        (n := k) (M_g := C_B * μ) (D := D_aut) (Δ := Δ_s * (C_B * μ))
        (by positivity) hD_aut_ge1 (by positivity)
        (fun j _ hjK q hq => (hB_bd j (by omega) q hq).2)
        (fun l hl1 hlk => by
          refine ⟨?_, ?_⟩
          · cases l with
            | zero => omega
            | succ l' =>
              cases l' with
              | zero =>
                have hid : iteratedFDeriv ℝ 1 (id : ℝ × ℝ → ℝ × ℝ) p =
                    (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
                  apply ContinuousMultilinearMap.ext; intro v; simp [iteratedFDeriv_one_apply]
                rw [hid, LinearIsometryEquiv.norm_map]
                exact ContinuousLinearMap.norm_id_le.trans hD_aut_ge1
              | succ l'' =>
                have hzero := iteratedFDeriv_ge_two_clm (ContinuousLinearMap.id ℝ (ℝ × ℝ))
                  (by omega : 2 ≤ l'' + 2) p
                change ‖iteratedFDeriv ℝ (l'' + 2) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p‖ ≤ D_aut
                rw [hzero, norm_zero]
                linarith [hD_aut_ge1]
          · have hbd := hΦ₂_M l hl1 (by omega) θ hθ p hp
            have hle : M_aut l ≤ D_aut := by
              have hsum := Finset.single_le_sum (f := M_aut)
                (fun i _ => by linarith [hM_aut_ge1 i]) (Finset.mem_range.mpr (by omega : l < K + 1))
              dsimp only [D_aut]; linarith
            exact hbd.trans hle)
        (fun l hlk => by
          have hbd := hΦ₂_diff l (by omega) θ hθ p hp
          have hle : C_s_diff l ≤ Δ_s := by
            have hsum := Finset.single_le_sum (f := C_s_diff)
              (fun i _ => hCs_nn i) (Finset.mem_range.mpr (by omega : l < K + 1))
            dsimp only [Δ_s]; linarith
          exact hbd.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
      have heq : ((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * (C_B * μ) * D_aut ^ k *
          (Δ_s * (C_B * μ)) =
          (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * C_B * D_aut ^ k * (Δ_s * C_B)) * μ ^ 2 := by
        ring
      exact h1.trans_eq heq
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ => iteratedFDeriv ℝ k (g_err τ) p)
      (s := Icc 0 (2 * Real.pi))
      (fun θ hθ => (hg_deriv θ hθ).differentiableAt)
      (fun θ hθ => by rw [(hg_deriv θ hθ).deriv]; exact hderiv_bd θ hθ)
      (convex_Icc 0 (2 * Real.pi)) (left_mem_Icc.mpr h2pi_pos.le) (right_mem_Icc.mpr h2pi_pos.le)
    rw [h0_zero, sub_zero, Real.norm_eq_abs, sub_zero, abs_of_pos h2pi_pos] at hmvt
    have hfun_scale : (fun q : ℝ × ℝ => F_aut q.1 q.2 - 2 * Real.pi * Bs q.1 q.2 / μ) =
        fun q => μ⁻¹ • g_err (2 * Real.pi) q := by
      ext q; dsimp only [F_aut, s_aut, g_err, smul_eq_mul]; field_simp [ne_of_gt hμ]
    rw [hfun_scale, iteratedFDeriv_const_smul_apply' (by exact ((hg_cd.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun q hq => ⟨hsub_I (right_mem_Icc.mpr h2pi_pos.le), hq⟩).contDiffAt (hU'_open.mem_nhds hp)).of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    have hk_le : (2 * Real.pi) * (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) *
        C_B * D_aut ^ k * (Δ_s * C_B)) ≤ C_F := by
      have h1 := Finset.single_le_sum (f := fun i =>
        (2 * Real.pi) * (((Fintype.card (OrderedFinpartition i) : ℝ) * ((i : ℝ) + 1)) *
          C_B * D_aut ^ i * (Δ_s * C_B)))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by omega : k < K + 1))
      dsimp only [C_F, C_F_raw]; linarith
    calc μ⁻¹ * ‖iteratedFDeriv ℝ k (g_err (2 * Real.pi)) p‖
        ≤ μ⁻¹ * ((((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) * C_B * D_aut ^ k * (Δ_s * C_B)) *
            μ ^ 2 * (2 * Real.pi)) := mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hμ.le)
      _ = ((2 * Real.pi) * (((Fintype.card (OrderedFinpartition k) : ℝ) * ((k : ℝ) + 1)) *
            C_B * D_aut ^ k * (Δ_s * C_B))) * μ := by field_simp [ne_of_gt hμ]
      _ ≤ C_F * μ := mul_le_mul_of_nonneg_right hk_le hμ.le
  -- C^K bound on Ω_aut - 2π (ω₀ + s) by comparing Ψ_aut with Ψ_lin(θ, (x̃, s, c)) = (x̃ + θ * s, s, c)!
  let L_lin : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun q => (q.2.1, 0, 0)
        map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r a => by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_zero, RingHom.id_apply] }
      1 fun q => by
        rw [one_mul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def, Real.norm_eq_abs, abs_zero]
        exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (max_le (by positivity) (by positivity))
  have hL_norm : ‖L_lin‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let Ψ_lin : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun θ q => (q.1 + θ * q.2.1, q.2.1, q.2.2)
  have hΨ_lin_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ_lin) (Ioo (-τ₃) (2 * Real.pi + τ₃) ×ˢ U₃) := by
    let S_lin := Ioo (-τ₃) (2 * Real.pi + τ₃) ×ˢ U₃
    have h1 : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ × ℝ => r.2.1 + r.1 * r.2.2.1) S_lin :=
      ((contDiffOn_fst (s := Set.univ)).comp (contDiffOn_snd (s := S_lin)) fun _ _ => trivial).add
        ((contDiffOn_fst (s := S_lin)).mul ((contDiffOn_fst (s := Set.univ)).comp
          ((contDiffOn_snd (s := Set.univ)).comp (contDiffOn_snd (s := S_lin)) fun _ _ => trivial) fun _ _ => trivial))
    have h2 : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ × ℝ => r.2.2) S_lin :=
      (contDiffOn_snd (s := Set.univ)).comp (contDiffOn_snd (s := S_lin)) fun _ _ => trivial
    exact h1.prodMk h2
  have hV₃_diff_bd : ∀ q ∈ W₃, ∀ j ≤ K,
      ‖iteratedFDeriv ℝ j (fun z => V₃ z - L_lin z) q‖ ≤ C_B * (μ + η ^ 2) := by
    intro q hq j hj
    have hfun : (fun z : ℝ × ℝ × ℝ => V₃ z - L_lin z) =
        fun z => (Bφ z.2.1 z.2.2, Bs z.2.1 z.2.2, (0 : ℝ)) := by
      ext z <;> simp [V₃, L_lin]
    rw [hfun]
    have hBφ_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Bφ z.2.1 z.2.2) q :=
      (hBφ_cd.contDiffAt (hW₂_open.mem_nhds hq.2)).comp q contDiffAt_snd
    have hBs_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Bs z.2.1 z.2.2) q :=
      (hBs_cd.contDiffAt (hW₂_open.mem_nhds hq.2)).comp q contDiffAt_snd
    have h1 := norm_iteratedFDeriv_prodMk_le hBφ_at (hBs_at.prodMk (contDiffAt_const (c := (0 : ℝ)))) j
    have h2 := norm_iteratedFDeriv_prodMk_le hBs_at (contDiffAt_const (c := (0 : ℝ))) j
    have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_right _ _
    have hBφ_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Bφ z.2.1 z.2.2) q‖ ≤ C_B * η ^ 2 :=
      (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) hsnd_norm
        hW₂_open hBφ_cd hq.2 j).trans (hB_bd j (by omega) q.2 hq.2).1
    have hBs_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Bs z.2.1 z.2.2) q‖ ≤ C_B * μ :=
      (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) hsnd_norm
        hW₂_open hBs_cd hq.2 j).trans (hB_bd j (by omega) q.2 hq.2).2
    have h0_le : ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) q‖ = 0 := by
      cases j with
      | zero => simp
      | succ j' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j')]
    rw [h0_le] at h2
    have hmax1 : C_B * η ^ 2 ≤ C_B * (μ + η ^ 2) := by nlinarith [hCB, hμ]
    have hmax2 : C_B * μ ≤ C_B * (μ + η ^ 2) := by nlinarith [hCB, sq_nonneg η]
    exact h1.trans (max_le (hBφ_le.trans hmax1) (h2.trans (max_le (hBs_le.trans hmax2) (by positivity))))
  have hΨ_diff := hCΩ_bd hW₃_open hW₃_conv hU₃_open hτ₃ (by linarith : 2 * Real.pi < 2 * Real.pi + τ₃)
    (W₀ := fun _ => L_lin) (W₁ := fun _ => V₃) (ε := C_B * (μ + η ^ 2)) (by positivity)
    (fun _ _ => L_lin.contDiff.contDiffOn) (fun _ _ => hV₃_cd)
    (fun _ _ q _ j hj1 _ => by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact hL_norm
        | succ j'' =>
          rw [iteratedFDeriv_ge_two_clm L_lin (by omega) q, norm_zero]; exact zero_le_one)
    (fun _ _ q hq j hj1 hjK => by
      have hsplit : V₃ = (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) + fun z => V₃ z - L_lin z := by
        funext z; simp
      have hL_at : ContDiffAt ℝ ∞ (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q := L_lin.contDiff.contDiffAt
      have hD_at : ContDiffAt ℝ ∞ (fun z => V₃ z - L_lin z) q :=
        (hV₃_cd.contDiffAt (hW₃_open.mem_nhds hq)).sub hL_at
      rw [hsplit, iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j)
        (hL_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))
        (hD_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))]
      have hL1 : ‖iteratedFDeriv ℝ j (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q‖ ≤ 1 := by
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact hL_norm
          | succ j'' => rw [iteratedFDeriv_ge_two_clm L_lin (by omega) q, norm_zero]; exact zero_le_one
      have hdiff1 := hV₃_diff_bd q hq j hjK
      have hCB2 : C_B * (μ + η ^ 2) ≤ 2 * C_B := by nlinarith [hCB, hμ1, hη2_le1]
      exact (norm_add_le _ _).trans (by linarith))
    (fun _ _ q hq j hjK => hV₃_diff_bd q hq j hjK)
    hΨ_lin_cd hΨ₃_cd
    (fun q _ => by simp [Ψ_lin]) hΨ₃_0
    (fun q hq t _ => ⟨⟨trivial, hK₂_sub (hU'_sub hq.2)⟩, by
      have h1 : HasDerivAt (fun τ => q.1 + τ * q.2.1) q.2.1 t := by
        simpa using ((hasDerivAt_id t).mul_const q.2.1).const_add q.1
      exact hasDerivAt_prodMk h1 (hasDerivAt_prodMk (hasDerivAt_const t q.2.1) (hasDerivAt_const t q.2.2))⟩)
    (fun q hq t ht => hΨ₃_ode q hq t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩)
  have hΩ_bound : ∀ k ≤ K, ∀ p ∈ U_s' ×ˢ U_c',
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (ω₀ + q.1)) p‖ ≤
        C_Ω * (μ + η ^ 2) := by
    intro k hk p hp
    have h0_in : ((0 : ℝ), p) ∈ U₃ := ⟨⟨by norm_num, by norm_num⟩, hp⟩
    let L_ins : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
    have hL_ins : ‖L_ins‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
        rw [one_mul]; change max |(0 : ℝ)| ‖q‖ ≤ ‖q‖; simp [abs_zero]
    have hev : (fun q : ℝ × ℝ => Ω_aut q.1 q.2 - 2 * Real.pi * (ω₀ + q.1)) =ᶠ[𝓝 p]
        (fun z : ℝ × ℝ × ℝ => (Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z).1) ∘ L_ins := by
      filter_upwards [hU'_open.mem_nhds hp] with q hq
      simp only [Function.comp_apply, L_ins, ContinuousLinearMap.inr_apply, Prod.fst_sub, Ψ_lin, zero_add]
      rw [hΩ_eq_Ψ q.1 hq.1 q.2 hq.2]
      ring
    rw [eventuallyEq_iteratedFDeriv hev k]
    have hdiff_on : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z) U₃ :=
      (hΨ₃_cd.sub hΨ_lin_cd).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨⟨by linarith, by linarith⟩, hz⟩
    have hdiff_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z) (L_ins p) :=
      hdiff_on.contDiffAt (hU₃_open.mem_nhds h0_in)
    have h1 := norm_iteratedFDeriv_comp_clm_le L_ins hL_ins hU₃_open (contDiff_fst.comp_contDiffOn hdiff_on) h0_in k
    have h2 := norm_iteratedFDeriv_fst_le hdiff_at k
    have h3 := hΨ_diff k hk (2 * Real.pi) (right_mem_Icc.mpr h2pi_pos.le) (L_ins p) h0_in
    have hCΩ_le : C_Ω_diff k * C_B ≤ C_Ω := by
      have hsum := Finset.single_le_sum (f := C_Ω_diff) (fun i _ => hCΩ_nn i)
        (Finset.mem_range.mpr (by omega : k < K + 1))
      dsimp only [C_Ω]
      have : C_Ω_diff k * C_B ≤ (∑ i ∈ Finset.range (K + 1), C_Ω_diff i) * C_B :=
        mul_le_mul_of_nonneg_right hsum (by linarith)
      linarith
    calc ‖iteratedFDeriv ℝ k ((fun z => (Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z).1) ∘ L_ins) p‖
        ≤ ‖iteratedFDeriv ℝ k (fun z => (Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z).1) (L_ins p)‖ := h1
      _ ≤ ‖iteratedFDeriv ℝ k (fun z => Ψ_aut (2 * Real.pi) z - Ψ_lin (2 * Real.pi) z) (L_ins p)‖ := h2
      _ ≤ C_Ω_diff k * (C_B * (μ + η ^ 2)) := h3
      _ = (C_Ω_diff k * C_B) * (μ + η ^ 2) := by ring
      _ ≤ C_Ω * (μ + η ^ 2) := mul_le_mul_of_nonneg_right hCΩ_le (by positivity)
  refine ⟨τ₂, hτ₂, s_aut,
    fun s hs c hc => congrArg Prod.fst (hΦ₂_0 (s, c) ⟨hs, hc⟩),
    fun s hs c hc θ hθ => ⟨(hΦ₂_ode (s, c) ⟨hs, hc⟩ θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).1.1, by
      have hd := hasDerivAt_fst (hΦ₂_ode (s, c) ⟨hs, hc⟩ θ ⟨by linarith [hθ.1, hτ₂], by linarith [hθ.2, hτ₂]⟩).2
      simpa only [V₂, s_aut, hΦ₂_snd (s, c) ⟨hs, hc⟩ θ hθ] using hd⟩,
    hs_aut_cd, hF_aut_cd, hΩ_aut_cd, hs_close, hF_bound, hΩ_bound⟩

/-- Helper: `2π`-periodicity shift by integer multiples of `2π`. -/
private lemma periodic_2pi_add_int {f : ℝ → ℝ} (hper : ∀ x, f (x + 2 * Real.pi) = f x) (x : ℝ) (n : ℤ) :
    f (x + n * (2 * Real.pi)) = f x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have heq : x + ((n : ℝ) + 1) * (2 * Real.pi) = (x + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by ring
    rw [heq, hper, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hper (x + (-(n : ℝ) - 1) * (2 * Real.pi))
    have heq : x + (-(n : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = x + -(n : ℝ) * (2 * Real.pi) := by ring
    rw [heq] at h1
    rw [← h1]
    have heq2 : x + (-(n : ℝ)) * (2 * Real.pi) = x + -(n : ℝ) * (2 * Real.pi) := rfl
    simpa [neg_mul] using ih

/-- Helper: constructs the shifted smooth 3D flow `Ψ_full` of the full time-dependent ODE on `[0, 2π]`
via the 4D augmented autonomous ODE `(θ, x̃, s, c)`. -/
private lemma exists_full_return_flow {K : ℕ} {C_B C_R s₀ c₀ δ δ_c μ η ε ω₀ : ℝ}
    (hCB : 1 ≤ C_B) (hCR : 0 ≤ C_R) (hδ : 0 < δ) (hδc : 0 < δ_c) (hμ : 0 < μ)
    (hμη : μ ≤ η) (hη1 : η ≤ 1) (hε : 0 ≤ ε)
    {Bφ Bs : ℝ → ℝ → ℝ} {Rφ Rs : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hBφ_cd : ContDiffOn ℝ ∞ (Function.uncurry Bφ) (Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)))
    (hBs_cd : ContDiffOn ℝ ∞ (Function.uncurry Bs) (Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)))
    (hB_bd : ∀ k ≤ K + 1, ∀ p ∈ Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c),
      ‖iteratedFDeriv ℝ k (Function.uncurry Bφ) p‖ ≤ C_B * η ^ 2 ∧
      ‖iteratedFDeriv ℝ k (Function.uncurry Bs) p‖ ≤ C_B * μ)
    (hRφ_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rφ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c))))
    (hRs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rs p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ (Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c))))
    (hRφ_per : ∀ θ x s c, Rφ θ (x + 2 * Real.pi) s c = Rφ θ x s c)
    (hRs_per : ∀ θ x s c, Rs θ (x + 2 * Real.pi) s c = Rs θ x s c)
    (hR_bd : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ k ≤ K,
      ∀ p ∈ Set.univ ×ˢ (Ioo (s₀ - 2 * δ) (s₀ + 2 * δ) ×ˢ Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)),
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => Rφ θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * ε ∧
      ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => Rs θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * ε)
    (hsmall : 2 * Real.pi * (C_B * μ + C_R * ε) < δ / 2) :
    let U_s := Ioo (s₀ - 2 * δ) (s₀ + 2 * δ)
    let U_c := Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)
    let U_s' := Ioo (s₀ - 5 * δ / 4) (s₀ + 5 * δ / 4)
    let U_c' := Ioo (c₀ - 3 * δ_c / 2) (c₀ + 3 * δ_c / 2)
    let W₃ : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ (U_s ×ˢ U_c)
    let U₃ : Set (ℝ × ℝ × ℝ) := Ioo (-2 * Real.pi) (4 * Real.pi) ×ˢ (U_s' ×ˢ U_c')
    let W₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun t q =>
      (q.2.1 + Bφ q.2.1 q.2.2 + Rφ t (q.1 + ω₀ * t) q.2.1 q.2.2,
        Bs q.2.1 q.2.2 + Rs t (q.1 + ω₀ * t) q.2.1 q.2.2, 0)
    ∃ τ₄ > (0 : ℝ), ∃ Ψ_full : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ),
      (∀ q ∈ U₃, Ψ_full 0 q = q) ∧
      (∀ q ∈ U₃, ∀ t ∈ Icc 0 (2 * Real.pi),
        Ψ_full t q ∈ W₃ ∧ HasDerivAt (fun s => Ψ_full s q) (W₁ t (Ψ_full t q)) t) ∧
      ContDiffOn ℝ ∞ (Function.uncurry Ψ_full) (Ioo (-τ₄) (2 * Real.pi + τ₄) ×ˢ U₃) := by
  intro U_s U_c U_s' U_c' W₃ U₃ W₁
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hη2_le1 : η ^ 2 ≤ 1 := by nlinarith [hμ, hμη, hη1]
  have hW₂_open : IsOpen (U_s ×ˢ U_c) := isOpen_Ioo.prod isOpen_Ioo
  have hU'_open : IsOpen (U_s' ×ˢ U_c') := isOpen_Ioo.prod isOpen_Ioo
  have hU₃_open : IsOpen U₃ := isOpen_Ioo.prod hU'_open
  let K₂ : Set (ℝ × ℝ) := Icc (s₀ - 7 * δ / 4) (s₀ + 7 * δ / 4) ×ˢ Icc (c₀ - 7 * δ_c / 4) (c₀ + 7 * δ_c / 4)
  have hK₂_comp : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
  have hK₂_sub : K₂ ⊆ U_s ×ˢ U_c := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hU'_sub : U_s' ×ˢ U_c' ⊆ K₂ := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  let V₄ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ := fun p =>
    (1, p.2.2.1 + Bφ p.2.2.1 p.2.2.2 + Rφ p.1 (p.2.1 + ω₀ * p.1) p.2.2.1 p.2.2.2,
      Bs p.2.2.1 p.2.2.2 + Rs p.1 (p.2.1 + ω₀ * p.1) p.2.2.1 p.2.2.2, 0)
  let W₄ : Set (ℝ × ℝ × ℝ × ℝ) := Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)
  have hW₄_open : IsOpen W₄ :=
    (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod ((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hW₂_open)
  have hV₄_cd : ContDiffOn ℝ ∞ V₄ W₄ := by
    have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1 + ω₀ * p.1, p.2.2)) W₄ :=
      contDiffOn_fst.prodMk
        (((contDiffOn_fst (s := Set.univ)).comp contDiffOn_snd fun _ _ => trivial).add
          (contDiffOn_const.mul contDiffOn_fst) |>.prodMk
          ((contDiffOn_snd (s := Set.univ)).comp contDiffOn_snd fun _ _ => trivial))
    have hproj2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2) W₄ :=
      (contDiffOn_snd (s := Set.univ)).comp contDiffOn_snd fun _ _ => trivial
    have hRφ4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rφ p.1 (p.2.1 + ω₀ * p.1) p.2.2.1 p.2.2.2) W₄ :=
      hRφ_cd.comp harg fun p hp => ⟨trivial, trivial, hp.2.2⟩
    have hRs4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rs p.1 (p.2.1 + ω₀ * p.1) p.2.2.1 p.2.2.2) W₄ :=
      hRs_cd.comp harg fun p hp => ⟨trivial, trivial, hp.2.2⟩
    have hs4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.1) W₄ :=
      (contDiffOn_fst (s := Set.univ)).comp hproj2 fun _ _ => trivial
    have hBφ4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Bφ p.2.2.1 p.2.2.2) W₄ :=
      hBφ_cd.comp hproj2 fun _ hp => hp.2.2
    have hBs4 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Bs p.2.2.1 p.2.2.2) W₄ :=
      hBs_cd.comp hproj2 fun _ hp => hp.2.2
    exact contDiffOn_const.prodMk (((hs4.add hBφ4).add hRφ4).prodMk ((hBs4.add hRs4).prodMk contDiffOn_const))
  let margin : ℝ := δ / 2 - 2 * Real.pi * (C_B * μ + C_R * ε)
  have hmargin : 0 < margin := sub_pos.mpr hsmall
  let W_Rs : Set (ℝ × ℝ × ℝ × ℝ) :=
    W₄ ∩ (fun p : ℝ × ℝ × ℝ × ℝ => |Rs p.1 p.2.1 p.2.2.1 p.2.2.2|) ⁻¹' Iio (C_R * ε + margin / (4 * Real.pi))
  have hW_Rs_open : IsOpen W_Rs :=
    hRs_cd.continuousOn.abs.isOpen_inter_preimage hW₄_open isOpen_Iio
  let K_per : Set (ℝ × ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ×ˢ K₂
  have hK_per_comp : IsCompact K_per := isCompact_Icc.prod (isCompact_Icc.prod hK₂_comp)
  have hK_per_sub : K_per ⊆ W_Rs := fun p hp => by
    refine ⟨⟨trivial, trivial, hK₂_sub hp.2.2⟩, ?_⟩
    have h0 := (hR_bd p.1 hp.1 0 (Nat.zero_le _) p.2 ⟨trivial, hK₂_sub hp.2.2⟩).2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have hpos : 0 < margin / (4 * Real.pi) := by positivity
    change |Rs p.1 p.2.1 p.2.2.1 p.2.2.2| < C_R * ε + margin / (4 * Real.pi)
    linarith
  obtain ⟨ρ₀, hρ₀_pos, hthick⟩ := hK_per_comp.exists_thickening_subset_open hW_Rs_open hK_per_sub
  let ρ : ℝ := min (ρ₀ / 2) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ_le : ρ ≤ ρ₀ / 2 := min_le_left _ _
  have hRs_ext : ∀ θ ∈ Icc (-ρ) (2 * Real.pi + ρ), ∀ x : ℝ, ∀ sc ∈ K₂,
      |Rs θ x sc.1 sc.2| < C_R * ε + margin / (4 * Real.pi) := by
    intro θ hθ x sc hsc
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    let x' : ℝ := x - m * (2 * Real.pi)
    have hx'_mem : x' ∈ Icc 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      dsimp only [x']; constructor <;> linarith
    have hRs_eq : Rs θ x sc.1 sc.2 = Rs θ x' sc.1 sc.2 := by
      have h1 := periodic_2pi_add_int (f := fun v => Rs θ v sc.1 sc.2) (fun v => hRs_per θ v sc.1 sc.2) x' m
      dsimp only [x'] at h1; rwa [sub_add_cancel] at h1
    rw [hRs_eq]
    let θ' : ℝ := max 0 (min (2 * Real.pi) θ)
    have hθ'_mem : θ' ∈ Icc 0 (2 * Real.pi) := ⟨le_max_left _ _, max_le h2pi_pos.le (min_le_left _ _)⟩
    have hdist_θ : |θ - θ'| < ρ₀ := by
      dsimp only [θ']
      by_cases hhi : θ ≤ 2 * Real.pi
      · rw [min_eq_right hhi]
        by_cases hlo : 0 ≤ θ
        · rw [max_eq_right hlo, sub_self, abs_zero]; exact hρ₀_pos
        · rw [max_eq_left (le_of_not_ge hlo), sub_zero, abs_of_neg (lt_of_not_ge hlo)]
          linarith [hθ.1, hρ_le, hρ₀_pos]
      · rw [min_eq_left (le_of_not_ge hhi), max_eq_right h2pi_pos.le, abs_of_pos (by linarith)]
        linarith [hθ.2, hρ_le, hρ₀_pos]
    have hmem_thick : (θ, x', sc) ∈ Metric.thickening ρ₀ K_per := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(θ', x', sc), ⟨hθ'_mem, hx'_mem, hsc⟩, ?_⟩
      rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
      exact hdist_θ
    exact (hthick hmem_thick).2
  have hK_ext_comp : IsCompact (Icc (-ρ) (2 * Real.pi + ρ) ×ˢ Icc 0 (2 * Real.pi) ×ˢ K₂) :=
    isCompact_Icc.prod (isCompact_Icc.prod hK₂_comp)
  obtain ⟨M_R_val, hMR_val⟩ := hK_ext_comp.exists_bound_of_continuousOn
    (hRφ_cd.continuousOn.mono fun p hp => ⟨trivial, trivial, hK₂_sub hp.2.2⟩)
  let M_R : ℝ := max M_R_val 0
  have hMR_nn : 0 ≤ M_R := le_max_right _ _
  have hRφ_ext : ∀ θ ∈ Icc (-ρ) (2 * Real.pi + ρ), ∀ x : ℝ, ∀ sc ∈ K₂,
      |Rφ θ x sc.1 sc.2| ≤ M_R := by
    intro θ hθ x sc hsc
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    let x' : ℝ := x - m * (2 * Real.pi)
    have hx'_mem : x' ∈ Icc 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      dsimp only [x']; constructor <;> linarith
    have hRφ_eq : Rφ θ x sc.1 sc.2 = Rφ θ x' sc.1 sc.2 := by
      have h1 := periodic_2pi_add_int (f := fun v => Rφ θ v sc.1 sc.2) (fun v => hRφ_per θ v sc.1 sc.2) x' m
      dsimp only [x'] at h1; rwa [sub_add_cancel] at h1
    rw [hRφ_eq, ← Real.norm_eq_abs]
    exact (hMR_val (θ, x', sc) ⟨hθ, hx'_mem, hsc⟩).trans (le_max_left _ _)
  let M_x4 : ℝ := 2 * Real.pi * (|s₀| + 2 * δ + C_B + M_R) + 1
  have hMx4_pos : 0 < M_x4 := by dsimp only [M_x4]; positivity
  let K₄ : Set (ℝ × ℝ × ℝ × ℝ) :=
    Icc (-ρ) (2 * Real.pi + ρ) ×ˢ Icc (-2 * Real.pi - M_x4) (4 * Real.pi + M_x4) ×ˢ K₂
  let U₄ : Set (ℝ × ℝ × ℝ × ℝ) := Ioo (-ρ) ρ ×ˢ U₃
  have hU₄_open : IsOpen U₄ := isOpen_Ioo.prod hU₃_open
  have hstay₄ : ∀ p ∈ U₄, ∀ t₁ ∈ Icc 0 (2 * Real.pi), ∀ γ : ℝ → ℝ × ℝ × ℝ × ℝ,
      γ 0 = p → (∀ t ∈ Icc 0 t₁, γ t ∈ W₄ ∧ HasDerivAt γ (V₄ (γ t)) t) → γ t₁ ∈ K₄ := by
    intro p hp t₁ ht₁ γ hγ0 hγ_ode
    have hθ_eq : ∀ t ∈ Icc 0 t₁, (γ t).1 = p.1 + t := fun t ht => by
      have h0 := eq_zero_of_hasDerivAt_zero ht₁.1 (f := fun s => (γ s).1 - (p.1 + s))
        (fun s hs => by
          have h1 := hasDerivAt_fst (hγ_ode s hs).2
          have h2 : HasDerivAt (fun τ => p.1 + τ) 1 s := (hasDerivAt_id s).const_add p.1
          convert h1.sub h2 using 1
          dsimp only [V₄]; ring) t ht
      simp only [hγ0, add_zero, sub_self] at h0
      linarith
    have hc_eq : ∀ t ∈ Icc 0 t₁, (γ t).2.2.2 = p.2.2.2 := fun t ht => by
      have h0 := eq_zero_of_hasDerivAt_zero ht₁.1
        (fun s hs => hasDerivAt_snd (hasDerivAt_snd (hasDerivAt_snd (hγ_ode s hs).2))) t ht
      rwa [hγ0] at h0
    let M_s : ℝ := C_B * μ + C_R * ε + margin / (4 * Real.pi)
    have hgap4 : 5 * δ / 4 + M_s * t₁ < 7 * δ / 4 := by
      have h1 : M_s * t₁ ≤ M_s * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht₁.2 (by positivity)
      have h2 : M_s * (2 * Real.pi) = 2 * Real.pi * (C_B * μ + C_R * ε) + margin / 2 := by
        dsimp only [M_s]; field_simp [ne_of_gt Real.pi_pos]; ring
      dsimp only [margin] at h2 ⊢; linarith
    have hs_bd := stay_in_interval_of_deriv_bound (f := fun t => (γ t).2.2.1) (s₀ := s₀)
      (r₁ := 5 * δ / 4) (r₂ := 7 * δ / 4) (M := M_s) (T := t₁)
      ht₁.1 (by positivity) hgap4
      (by rw [hγ0, abs_le]; constructor <;> linarith [hp.2.2.1.1, hp.2.2.1.2])
      (fun t ht => (hasDerivAt_fst (hasDerivAt_snd (hasDerivAt_snd (hγ_ode t ht).2))).differentiableAt)
      (fun t ht hs_in => by
        rw [(hasDerivAt_fst (hasDerivAt_snd (hasDerivAt_snd (hγ_ode t ht).2))).deriv]
        dsimp only [V₄]
        have hsc_K₂ : (γ t).2.2 ∈ K₂ := ⟨abs_le.mp hs_in |> fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩,
          by rw [hc_eq t ht]; exact ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.2]⟩⟩
        have hθ_in : (γ t).1 ∈ Icc (-ρ) (2 * Real.pi + ρ) := by
          rw [hθ_eq t ht]; constructor <;> linarith [hp.1.1, hp.1.2, ht.1, ht.2, ht₁.2]
        have hBs0 : |Bs (γ t).2.2.1 (γ t).2.2.2| ≤ C_B * μ := by
          have := (hB_bd 0 (Nat.zero_le _) (γ t).2.2 (hγ_ode t ht).1.2.2).2
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
          exact this
        have hRs0 := (hRs_ext (γ t).1 hθ_in ((γ t).2.1 + ω₀ * (γ t).1) (γ t).2.2 hsc_K₂).le
        have htri := abs_add_le (Bs (γ t).2.2.1 (γ t).2.2.2) (Rs (γ t).1 ((γ t).2.1 + ω₀ * (γ t).1) (γ t).2.2.1 (γ t).2.2.2)
        dsimp only [M_s]; linarith only [htri, hBs0, hRs0])
    have hx_bd : |(γ t₁).2.1 - p.2.1| ≤ M_x4 := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => (γ t).2.1) (s := Icc 0 t₁)
        (C := |s₀| + 2 * δ + C_B + M_R)
        (fun t ht => (hasDerivAt_fst (hasDerivAt_snd (hγ_ode t ht).2)).differentiableAt)
        (fun t ht => by
          rw [Real.norm_eq_abs, (hasDerivAt_fst (hasDerivAt_snd (hγ_ode t ht).2)).deriv]
          dsimp only [V₄]
          have hs_t : |(γ t).2.2.1 - s₀| ≤ 7 * δ / 4 := (hs_bd t ht).trans (by
            have : M_s * t ≤ M_s * t₁ := mul_le_mul_of_nonneg_left ht.2 (by positivity)
            linarith [hgap4])
          have hsc_K₂ : (γ t).2.2 ∈ K₂ := ⟨abs_le.mp hs_t |> fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩,
            by rw [hc_eq t ht]; exact ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.2]⟩⟩
          have hθ_in : (γ t).1 ∈ Icc (-ρ) (2 * Real.pi + ρ) := by
            rw [hθ_eq t ht]; constructor <;> linarith [hp.1.1, hp.1.2, ht.1, ht.2, ht₁.2]
          have hs_abs : |(γ t).2.2.1| ≤ |s₀| + 2 * δ := by
            have := (hγ_ode t ht).1.2.2.1
            rw [abs_le]; constructor <;> linarith [this.1, this.2, neg_abs_le s₀, le_abs_self s₀]
          have hBφ0 : |Bφ (γ t).2.2.1 (γ t).2.2.2| ≤ C_B := by
            have h0 := (hB_bd 0 (Nat.zero_le _) (γ t).2.2 (hγ_ode t ht).1.2.2).1
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
            dsimp only [Function.uncurry] at h0
            nlinarith [h0, hCB, hη2_le1]
          have hRφ0 := hRφ_ext (γ t).1 hθ_in ((γ t).2.1 + ω₀ * (γ t).1) (γ t).2.2 hsc_K₂
          have ht1 := abs_add_le ((γ t).2.2.1 + Bφ (γ t).2.2.1 (γ t).2.2.2)
            (Rφ (γ t).1 ((γ t).2.1 + ω₀ * (γ t).1) (γ t).2.2.1 (γ t).2.2.2)
          have ht2 := abs_add_le (γ t).2.2.1 (Bφ (γ t).2.2.1 (γ t).2.2.2)
          linarith only [ht1, ht2, hs_abs, hBφ0, hRφ0])
        (convex_Icc 0 t₁) (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hγ0, sub_zero, abs_of_nonneg ht₁.1] at hmvt
      have hpos : 0 ≤ |s₀| + 2 * δ + C_B + M_R := by positivity
      have h1 := mul_le_mul_of_nonneg_left ht₁.2 hpos
      have h2 : (|s₀| + 2 * δ + C_B + M_R) * (2 * Real.pi) ≤ M_x4 := by dsimp only [M_x4]; linarith
      linarith only [hmvt, h1, h2]
    refine ⟨by rw [hθ_eq t₁ (right_mem_Icc.mpr ht₁.1)]; constructor <;> linarith [hp.1.1, hp.1.2, ht₁.1, ht₁.2],
      ⟨by linarith [(abs_le.mp hx_bd).1, hp.2.1.1], by linarith [(abs_le.mp hx_bd).2, hp.2.1.2]⟩,
      abs_le.mp ((hs_bd t₁ (right_mem_Icc.mpr ht₁.1)).trans hgap4.le) |> fun ⟨a, b⟩ => ⟨by linarith, by linarith⟩,
      by rw [hc_eq t₁ (right_mem_Icc.mpr ht₁.1)]; exact ⟨by linarith [hp.2.2.2.1], by linarith [hp.2.2.2.2]⟩⟩
  obtain ⟨τ₄, hτ₄, Φ₄, hΦ₄_0, hΦ₄_ode, hΦ₄_cd⟩ :=
    exists_forward_flow_smooth hW₄_open hV₄_cd (isCompact_Icc.prod (isCompact_Icc.prod hK₂_comp))
      (fun p hp => ⟨trivial, trivial, hK₂_sub hp.2.2⟩) hU₄_open
      (fun p hp => ⟨⟨hp.1.1.le, by linarith [hp.1.2, h2pi_pos]⟩,
        ⟨by linarith [hp.2.1.1, hMx4_pos], by linarith [hp.2.1.2, hMx4_pos]⟩, hU'_sub hp.2.2⟩)
      h2pi_pos hstay₄
  let Ψ_full : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun t q => (Φ₄ t (0, q)).2
  have hΦ₄_fst : ∀ q ∈ U₃, ∀ t ∈ Icc 0 (2 * Real.pi), (Φ₄ t (0, q)).1 = t := by
    intro q hq t ht
    have h0q : ((0 : ℝ), q) ∈ U₄ := ⟨⟨by linarith, hρ_pos⟩, hq⟩
    have h0 := eq_zero_of_hasDerivAt_zero h2pi_pos.le (f := fun s => (Φ₄ s (0, q)).1 - s)
      (fun s hs => by
        have h1 := hasDerivAt_fst (hΦ₄_ode _ h0q s ⟨by linarith [hs.1, hτ₄], by linarith [hs.2, hτ₄]⟩).2
        convert h1.sub (hasDerivAt_id s) using 1
        · funext τ; rfl
        · change (0 : ℝ) = 1 - 1; ring) t ht
    have hinit : (Φ₄ 0 (0, q)).1 = 0 := congrArg Prod.fst (hΦ₄_0 _ h0q)
    simp only [hinit, sub_self] at h0
    linarith
  refine ⟨τ₄, hτ₄, Ψ_full,
    fun q hq => by dsimp only [Ψ_full]; rw [hΦ₄_0 (0, q) ⟨⟨by linarith, hρ_pos⟩, hq⟩],
    fun q hq t ht => ?_, ?_⟩
  · have h0q : ((0 : ℝ), q) ∈ U₄ := ⟨⟨by linarith, hρ_pos⟩, hq⟩
    have hode := hΦ₄_ode _ h0q t ⟨by linarith [ht.1, hτ₄], by linarith [ht.2, hτ₄]⟩
    refine ⟨hode.1.2, ?_⟩
    have hd := hasDerivAt_snd hode.2
    have hθ := hΦ₄_fst q hq t ht
    simpa only [Ψ_full, W₁, V₄, hθ] using hd
  · have harg : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ × ℝ × ℝ => (r.1, ((0 : ℝ), r.2)))
        (Ioo (-τ₄) (2 * Real.pi + τ₄) ×ˢ U₃) :=
      contDiffOn_fst.prodMk (contDiffOn_const.prodMk contDiffOn_snd)
    exact contDiff_snd.comp_contDiffOn (hΦ₄_cd.comp harg fun r hr => ⟨hr.1, ⟨⟨by linarith, hρ_pos⟩, hr.2⟩⟩)

/-- **Part A.2 — Full `2π`-Return Map Integration & `C^K` Perturbation Bounds (`full_return_map_perturbation`):**
For any `K ≥ 1`, `C_B ≥ 1`, `C_R ≥ 0`, there exists `C_err > 0` **completely independent of `ω₀, μ, η, ε, s₀, c₀, δ, δ_c`**
such that for any smooth `2π`-periodic (in `x`) perturbation `Rφ, Rs` bounded in spatial `C^K` by `C_R * ε`:
1. The exact `2π`-return map `(X, S)` of `x' = ω₀ + s + Bφ + Rφ, s' = Bs + Rs` exists, is unique,
   is `C^∞` on `Set.univ ×ˢ (U_s' ×ˢ U_c')`, and satisfies the periodic lift identities
   `X(x + 2π, s, c) = X(x, s, c) + 2π` and `S(x + 2π, s, c) = S(x, s, c)`.
2. Decomposing `e(x, s, c) := X(x, s, c) - x - Ω_aut(s, c)` and
   `f(x, s, c) := S(x, s, c) - s - μ * F_aut(s, c)`:
   for every `k ≤ K` and every `p ∈ Set.univ ×ˢ (U_s' ×ˢ U_c')`:
   `‖iteratedFDeriv ℝ k (fun q => (e q.1 q.2.1 q.2.2, f q.1 q.2.1 q.2.2)) p‖ ≤ C_err * ε`! -/
theorem full_return_map_perturbation (K : ℕ) (hK : 1 ≤ K) {C_B C_R : ℝ}
    (hCB : 1 ≤ C_B) (hCR : 0 ≤ C_R) :
    ∃ C_err > (0 : ℝ),
      ∀ {s₀ c₀ δ δ_c μ η ε ω₀ : ℝ},
        0 < δ → 0 < δ_c → 0 < μ → μ ≤ η → η ≤ 1 → 0 ≤ ε → ε ≤ 1 →
        ∀ {Bφ Bs : ℝ → ℝ → ℝ} {Rφ Rs : ℝ → ℝ → ℝ → ℝ → ℝ},
          let U_s := Ioo (s₀ - 2 * δ) (s₀ + 2 * δ)
          let U_c := Ioo (c₀ - 2 * δ_c) (c₀ + 2 * δ_c)
          let U_s' := Ioo (s₀ - 5 * δ / 4) (s₀ + 5 * δ / 4)
          let U_c' := Ioo (c₀ - 3 * δ_c / 2) (c₀ + 3 * δ_c / 2)
          ContDiffOn ℝ ∞ (Function.uncurry Bφ) (U_s ×ˢ U_c) →
          ContDiffOn ℝ ∞ (Function.uncurry Bs) (U_s ×ˢ U_c) →
          (∀ k ≤ K + 1, ∀ p ∈ U_s ×ˢ U_c,
            ‖iteratedFDeriv ℝ k (Function.uncurry Bφ) p‖ ≤ C_B * η ^ 2 ∧
            ‖iteratedFDeriv ℝ k (Function.uncurry Bs) p‖ ≤ C_B * μ) →
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rφ p.1 p.2.1 p.2.2.1 p.2.2.2)
            (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) →
          ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ => Rs p.1 p.2.1 p.2.2.1 p.2.2.2)
            (Set.univ ×ˢ Set.univ ×ˢ (U_s ×ˢ U_c)) →
          (∀ θ x s c, Rφ θ (x + 2 * Real.pi) s c = Rφ θ x s c) →
          (∀ θ x s c, Rs θ (x + 2 * Real.pi) s c = Rs θ x s c) →
          (∀ θ ∈ Icc 0 (2 * Real.pi), ∀ k ≤ K, ∀ p ∈ Set.univ ×ˢ (U_s ×ˢ U_c),
            ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => Rφ θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * ε ∧
            ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => Rs θ q.1 q.2.1 q.2.2) p‖ ≤ C_R * ε) →
          2 * Real.pi * (C_B * μ + C_R * ε) < δ / 2 →
          ∃ s_aut : ℝ → ℝ → ℝ → ℝ, ∃ X S : ℝ → ℝ → ℝ → ℝ,
            let F_aut : ℝ → ℝ → ℝ := fun s c => (s_aut (2 * Real.pi) s c - s) / μ
            let Ω_aut : ℝ → ℝ → ℝ := fun s c =>
              2 * Real.pi * ω₀ + ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_aut θ s c + Bφ (s_aut θ s c) c)
            let e : ℝ → ℝ → ℝ → ℝ := fun x s c => X x s c - x - Ω_aut s c
            let f : ℝ → ℝ → ℝ → ℝ := fun x s c => S x s c - s - μ * F_aut s c
            (∀ s ∈ U_s', ∀ c ∈ U_c', s_aut 0 s c = s ∧
              ∀ θ ∈ Icc 0 (2 * Real.pi), s_aut θ s c ∈ U_s ∧
                HasDerivAt (fun t => s_aut t s c) (Bs (s_aut θ s c) c) θ) ∧
            (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
              ∃ x_t s_t : ℝ → ℝ, x_t 0 = x ∧ s_t 0 = s ∧
                x_t (2 * Real.pi) = X x s c ∧ s_t (2 * Real.pi) = S x s c ∧
                ∀ θ ∈ Icc 0 (2 * Real.pi), s_t θ ∈ U_s ∧
                  HasDerivAt x_t (ω₀ + s_t θ + Bφ (s_t θ) c + Rφ θ (x_t θ) (s_t θ) c) θ ∧
                  HasDerivAt s_t (Bs (s_t θ) c + Rs θ (x_t θ) (s_t θ) c) θ) ∧
            ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (X p.1 p.2.1 p.2.2, S p.1 p.2.1 p.2.2))
              (Set.univ ×ˢ (U_s' ×ˢ U_c')) ∧
            (∀ x : ℝ, ∀ s ∈ U_s', ∀ c ∈ U_c',
              X (x + 2 * Real.pi) s c = X x s c + 2 * Real.pi ∧
              S (x + 2 * Real.pi) s c = S x s c) ∧
            (∀ k ≤ K, ∀ p ∈ Set.univ ×ˢ (U_s' ×ˢ U_c'),
              ‖iteratedFDeriv ℝ k (fun q : ℝ × ℝ × ℝ => (e q.1 q.2.1 q.2.2, f q.1 q.2.1 q.2.2)) p‖ ≤
                C_err * ε) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  obtain ⟨C_diff, hCd_nn, hCd_bd⟩ := flow_iteratedFDeriv_diff_bound.{0} K h2pi_pos.le
    (by positivity : (0 : ℝ) ≤ 1 + 2 * C_B) (by positivity : (0 : ℝ) ≤ 1 + 2 * C_B + C_R)
  let C_err : ℝ := (∑ k ∈ Finset.range (K + 1), C_diff k) * C_R + 1
  have hCerr_pos : 0 < C_err := by
    have : 0 ≤ ∑ k ∈ Finset.range (K + 1), C_diff k := Finset.sum_nonneg fun k _ => hCd_nn k
    positivity
  refine ⟨C_err, hCerr_pos, ?_⟩
  intro s₀ c₀ δ δ_c μ η ε ω₀ hδ hδc hμ hμη hη1 hε hε1 Bφ Bs Rφ Rs U_s U_c U_s' U_c'
    hBφ_cd hBs_cd hB_bd hRφ_cd hRs_cd hRφ_per hRs_per hR_bd hsmall
  have hμ1 : μ ≤ 1 := hμη.trans hη1
  have hη2_le1 : η ^ 2 ≤ 1 := by nlinarith [hμ, hμη, hη1]
  have hW₂_open : IsOpen (U_s ×ˢ U_c) := isOpen_Ioo.prod isOpen_Ioo
  have hW₂_conv : Convex ℝ (U_s ×ˢ U_c) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have hU'_open : IsOpen (U_s' ×ˢ U_c') := isOpen_Ioo.prod isOpen_Ioo
  let K₂ : Set (ℝ × ℝ) := Icc (s₀ - 7 * δ / 4) (s₀ + 7 * δ / 4) ×ˢ Icc (c₀ - 7 * δ_c / 4) (c₀ + 7 * δ_c / 4)
  have hK₂_comp : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
  have hK₂_sub : K₂ ⊆ U_s ×ˢ U_c := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  have hU'_sub : U_s' ×ˢ U_c' ⊆ K₂ := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  -- 1. Get the autonomous radial flow s_aut from autonomous_return_flow!
  obtain ⟨_, _, _, _, haut⟩ := autonomous_return_flow K hK hCB
  have hsmall_aut : 2 * Real.pi * (C_B * μ) < δ / 2 := by
    have : 0 ≤ 2 * Real.pi * (C_R * ε) := by positivity
    linarith [hsmall, this]
  obtain ⟨τ_aut, hτ_aut, s_aut, hs_aut0, hs_aut_ode, hs_aut_cd, _, _, _, _, _⟩ :=
    haut (ω₀ := ω₀) hδ hδc hμ hμη hη1 hBφ_cd hBs_cd hB_bd hsmall_aut
  -- 2. Build the 3D autonomous flow Ψ_aut on Ioo (-2π) (4π) ×ˢ U_s' ×ˢ U_c'
  let V₃ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.2.1 + Bφ q.2.1 q.2.2, Bs q.2.1 q.2.2, 0)
  let W₃ : Set (ℝ × ℝ × ℝ) := Set.univ ×ˢ (U_s ×ˢ U_c)
  have hW₃_open : IsOpen W₃ := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod hW₂_open
  have hW₃_conv : Convex ℝ W₃ := convex_univ.prod hW₂_conv
  have hV₃_cd : ContDiffOn ℝ ∞ V₃ W₃ := by
    have hproj : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2) W₃ := contDiffOn_snd
    exact (((contDiffOn_fst (s := Set.univ)).comp hproj fun _ _ => trivial).add
      (hBφ_cd.comp hproj fun _ hq => hq.2)).prodMk ((hBs_cd.comp hproj fun _ hq => hq.2).prodMk contDiffOn_const)
  let U₃ : Set (ℝ × ℝ × ℝ) := Ioo (-2 * Real.pi) (4 * Real.pi) ×ˢ (U_s' ×ˢ U_c')
  have hU₃_open : IsOpen U₃ := isOpen_Ioo.prod hU'_open
  let M_x0 : ℝ := 2 * Real.pi * (|s₀| + 2 * δ + C_B) + 1
  have hMx0_pos : 0 < M_x0 := by dsimp only [M_x0]; positivity
  let K₃ : Set (ℝ × ℝ × ℝ) := Icc (-2 * Real.pi - M_x0) (4 * Real.pi + M_x0) ×ˢ K₂
  have hstay₃ : ∀ q ∈ U₃, ∀ t₁ ∈ Icc 0 (2 * Real.pi), ∀ γ : ℝ → ℝ × ℝ × ℝ,
      γ 0 = q → (∀ t ∈ Icc 0 t₁, γ t ∈ W₃ ∧ HasDerivAt γ (V₃ (γ t)) t) → γ t₁ ∈ K₃ := by
    intro q hq t₁ ht₁ γ hγ0 hγ_ode
    have hc_eq : ∀ t ∈ Icc 0 t₁, (γ t).2.2 = q.2.2 := fun t ht => by
      have h0 := eq_zero_of_hasDerivAt_zero ht₁.1 (fun s hs => hasDerivAt_snd (hasDerivAt_snd (hγ_ode s hs).2)) t ht
      rwa [hγ0] at h0
    have hgap1 : 5 * δ / 4 + C_B * μ * t₁ < 7 * δ / 4 := by
      have h1 : C_B * μ * t₁ ≤ C_B * μ * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht₁.2 (by positivity)
      linarith [hsmall_aut, h1]
    have hs_bd := stay_in_interval_of_deriv_bound (f := fun t => (γ t).2.1) (s₀ := s₀)
      (r₁ := 5 * δ / 4) (r₂ := 7 * δ / 4) (M := C_B * μ) (T := t₁)
      ht₁.1 (by positivity) hgap1
      (by rw [hγ0, abs_le]; constructor <;> linarith [hq.2.1.1, hq.2.1.2])
      (fun t ht => (hasDerivAt_fst (hasDerivAt_snd (hγ_ode t ht).2)).differentiableAt)
      (fun t ht _ => by
        rw [(hasDerivAt_fst (hasDerivAt_snd (hγ_ode t ht).2)).deriv]
        dsimp only [V₃]
        have h0 := (hB_bd 0 (Nat.zero_le _) (γ t).2 (hγ_ode t ht).1.2).2
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
        exact h0)
      t₁ (right_mem_Icc.mpr ht₁.1)
    have hx_bd : |(γ t₁).1 - q.1| ≤ M_x0 := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => (γ t).1) (s := Icc 0 t₁)
        (C := |s₀| + 2 * δ + C_B)
        (fun t ht => (hasDerivAt_fst (hγ_ode t ht).2).differentiableAt)
        (fun t ht => by
          rw [Real.norm_eq_abs, (hasDerivAt_fst (hγ_ode t ht).2).deriv]
          dsimp only [V₃]
          have hs_in : (γ t).2.1 ∈ U_s := (hγ_ode t ht).1.2.1
          have hB_0 : |Bφ (γ t).2.1 (γ t).2.2| ≤ C_B * η ^ 2 := by
            have := (hB_bd 0 (Nat.zero_le _) (γ t).2 (hγ_ode t ht).1.2).1
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
            exact this
          have hs_abs : |(γ t).2.1| ≤ |s₀| + 2 * δ := by
            rw [abs_le]; constructor <;> linarith [hs_in.1, hs_in.2, neg_abs_le s₀, le_abs_self s₀]
          have htri := abs_add_le (γ t).2.1 (Bφ (γ t).2.1 (γ t).2.2)
          have hCBη : C_B * η ^ 2 ≤ C_B := by nlinarith [hCB, hη2_le1]
          linarith only [htri, hs_abs, hB_0, hCBη])
        (convex_Icc 0 t₁) (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hγ0, sub_zero, abs_of_nonneg ht₁.1] at hmvt
      have hpos : 0 ≤ |s₀| + 2 * δ + C_B := by positivity
      have h1 := mul_le_mul_of_nonneg_left ht₁.2 hpos
      have h2 : (|s₀| + 2 * δ + C_B) * (2 * Real.pi) ≤ M_x0 := by dsimp only [M_x0]; linarith
      linarith only [hmvt, h1, h2]
    refine ⟨⟨by linarith [(abs_le.mp hx_bd).1, hq.1.1], by linarith [(abs_le.mp hx_bd).2, hq.1.2]⟩,
      abs_le.mp (hs_bd.trans hgap1.le) |> fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
      by rw [hc_eq t₁ (right_mem_Icc.mpr ht₁.1)]; exact ⟨by linarith [hq.2.2.1], by linarith [hq.2.2.2]⟩⟩
  obtain ⟨τ₃, hτ₃, Ψ_aut, hΨ₃_0, hΨ₃_ode, hΨ₃_cd⟩ :=
    exists_forward_flow_smooth hW₃_open hV₃_cd (isCompact_Icc.prod hK₂_comp)
      (fun q hq => ⟨trivial, hK₂_sub hq.2⟩) hU₃_open
      (fun q hq => ⟨⟨by linarith [hq.1.1, hMx0_pos], by linarith [hq.1.2, hMx0_pos]⟩, hU'_sub hq.2⟩)
      h2pi_pos hstay₃
  -- Relate Ψ_aut (2π) (x, s, c) to (x + Ω_aut s c - 2π ω₀, s_aut (2π) s c, c)!
  have hΨ_aut_vals : ∀ q ∈ U₃,
      (Ψ_aut (2 * Real.pi) q).1 = q.1 + ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (s_aut θ q.2.1 q.2.2 + Bφ (s_aut θ q.2.1 q.2.2) q.2.2) ∧
      (Ψ_aut (2 * Real.pi) q).2.1 = s_aut (2 * Real.pi) q.2.1 q.2.2 := by
    intro q hq
    have hV₂_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (Bs p.1 p.2, (0 : ℝ))) (U_s ×ˢ U_c) :=
      hBs_cd.prodMk contDiffOn_const
    have hs_eq : ∀ θ ∈ Icc 0 (2 * Real.pi), (Ψ_aut θ q).2 = (s_aut θ q.2.1 q.2.2, q.2.2) := by
      intro θ hθ
      exact ode_unique_Icc_zero (γ₁ := fun t => (Ψ_aut t q).2) (γ₂ := fun t => (s_aut t q.2.1 q.2.2, q.2.2))
        hW₂_open hW₂_conv hV₂_cd (by positivity : (0 : ℝ) ≤ C_B) h2pi_pos.le
        (fun p hp => by
          have h1 := norm_iteratedFDeriv_prodMk_le (hBs_cd.contDiffAt (hW₂_open.mem_nhds hp)) (contDiffAt_const (c := (0 : ℝ))) 1
          rw [iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero] at h1
          exact h1.trans (max_le ((hB_bd 1 (by omega) p hp).2.trans (by nlinarith [hCB, hμ1])) (by positivity)))
        (fun t ht => (hΨ₃_ode q hq t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩).1.2)
        (fun t ht => ⟨(hs_aut_ode q.2.1 hq.2.1 q.2.2 hq.2.2 t ht).1, (hK₂_sub (hU'_sub hq.2)).2⟩)
        (fun t ht => hasDerivAt_snd (hΨ₃_ode q hq t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩).2)
        (fun t ht => hasDerivAt_prodMk (hs_aut_ode q.2.1 hq.2.1 q.2.2 hq.2.2 t ht).2 (hasDerivAt_const t q.2.2))
        (by rw [hΨ₃_0 q hq, hs_aut0 q.2.1 hq.2.1 q.2.2 hq.2.2]) θ hθ
    refine ⟨?_, congrArg Prod.fst (hs_eq (2 * Real.pi) (right_mem_Icc.mpr h2pi_pos.le))⟩
    have hd : ∀ θ ∈ Icc 0 (2 * Real.pi),
        HasDerivAt (fun t => (Ψ_aut t q).1) (s_aut θ q.2.1 q.2.2 + Bφ (s_aut θ q.2.1 q.2.2) q.2.2) θ := by
      intro θ hθ
      have h1 := hasDerivAt_fst (hΨ₃_ode q hq θ ⟨by linarith [hθ.1, hτ₃], by linarith [hθ.2, hτ₃]⟩).2
      have h2 := hs_eq θ hθ
      simpa only [V₃, h2] using h1
    have hcont : ContinuousOn (fun θ => s_aut θ q.2.1 q.2.2 + Bφ (s_aut θ q.2.1 q.2.2) q.2.2) (Icc 0 (2 * Real.pi)) := by
      have hs_c1 : ContinuousOn (fun θ => s_aut θ q.2.1 q.2.2) (Icc 0 (2 * Real.pi)) :=
        fun θ hθ => (hs_aut_ode q.2.1 hq.2.1 q.2.2 hq.2.2 θ hθ).2.continuousAt.continuousWithinAt
      have hs_c : ContinuousOn (fun θ => (s_aut θ q.2.1 q.2.2, q.2.2)) (Icc 0 (2 * Real.pi)) :=
        hs_c1.prodMk continuousOn_const
      exact (continuous_fst.comp_continuousOn hs_c).add
        (hBφ_cd.continuousOn.comp hs_c fun θ hθ =>
          ⟨(hs_aut_ode q.2.1 hq.2.1 q.2.2 hq.2.2 θ hθ).1, (hK₂_sub (hU'_sub hq.2)).2⟩)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => hd θ (by rwa [uIcc_of_le h2pi_pos.le] at hθ))
      (hcont.intervalIntegrable_of_Icc h2pi_pos.le)
    have h0val : (Ψ_aut 0 q).1 = q.1 := congrArg Prod.fst (hΨ₃_0 q hq)
    linarith
  -- 3. Build the shifted full 3D flow Ψ_full via exists_full_return_flow!
  let W₁ : ℝ → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) := fun t q =>
    (q.2.1 + Bφ q.2.1 q.2.2 + Rφ t (q.1 + ω₀ * t) q.2.1 q.2.2,
      Bs q.2.1 q.2.2 + Rs t (q.1 + ω₀ * t) q.2.1 q.2.2, 0)
  obtain ⟨τ₄, hτ₄, Ψ_full, hΨ_full_0, hΨ_full_ode, hΨ_full_cd⟩ :=
    exists_full_return_flow hCB hCR hδ hδc hμ hμη hη1 hε
      hBφ_cd hBs_cd hB_bd hRφ_cd hRs_cd hRφ_per hRs_per hR_bd hsmall
  -- Smoothness and C^K bounds of W₁ vs V₃
  have hW₁_cd : ∀ t ∈ Icc 0 (2 * Real.pi), ContDiffOn ℝ ∞ (W₁ t) W₃ := by
    intro t _
    have hshift : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => (t, q.1 + ω₀ * t, q.2)) W₃ :=
      contDiffOn_const.prodMk (((contDiffOn_fst (s := W₃)).add contDiffOn_const).prodMk contDiffOn_snd)
    have hRφt : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Rφ t (q.1 + ω₀ * t) q.2.1 q.2.2) W₃ :=
      hRφ_cd.comp hshift fun q hq => ⟨trivial, trivial, hq.2⟩
    have hRst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Rs t (q.1 + ω₀ * t) q.2.1 q.2.2) W₃ :=
      hRs_cd.comp hshift fun q hq => ⟨trivial, trivial, hq.2⟩
    exact (((contDiffOn_fst (s := Set.univ)).comp (contDiffOn_snd (s := W₃)) fun _ _ => trivial).add
      (hBφ_cd.comp (contDiffOn_snd (s := W₃)) fun _ hq => hq.2) |>.add hRφt).prodMk
      (((hBs_cd.comp (contDiffOn_snd (s := W₃)) fun _ hq => hq.2).add hRst).prodMk contDiffOn_const)
  have hW₁_diff_bd : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ q ∈ W₃, ∀ j ≤ K,
      ‖iteratedFDeriv ℝ j (fun z => W₁ t z - V₃ z) q‖ ≤ C_R * ε := by
    intro t ht q hq j hj
    have hfun : (fun z : ℝ × ℝ × ℝ => W₁ t z - V₃ z) =
        fun z => (Rφ t (z.1 + ω₀ * t) z.2.1 z.2.2, Rs t (z.1 + ω₀ * t) z.2.1 z.2.2, (0 : ℝ)) := by
      ext z <;> simp [W₁, V₃]
    rw [hfun]
    have hshift : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => (t, z.1 + ω₀ * t, z.2)) W₃ :=
      contDiffOn_const.prodMk (((contDiffOn_fst (s := W₃)).add contDiffOn_const).prodMk contDiffOn_snd)
    have hRφ_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Rφ t (z.1 + ω₀ * t) z.2.1 z.2.2) q :=
      (hRφ_cd.comp hshift fun z hz => ⟨trivial, trivial, hz.2⟩).contDiffAt (hW₃_open.mem_nhds hq)
    have hRs_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Rs t (z.1 + ω₀ * t) z.2.1 z.2.2) q :=
      (hRs_cd.comp hshift fun z hz => ⟨trivial, trivial, hz.2⟩).contDiffAt (hW₃_open.mem_nhds hq)
    have h1 := norm_iteratedFDeriv_prodMk_le hRφ_at (hRs_at.prodMk (contDiffAt_const (c := (0 : ℝ)))) j
    have h2 := norm_iteratedFDeriv_prodMk_le hRs_at (contDiffAt_const (c := (0 : ℝ))) j
    have hq_eq : q + (ω₀ * t, 0, 0) = (q.1 + ω₀ * t, q.2.1, q.2.2) := by
      rcases q with ⟨qx, qs, qc⟩; simp
    have hRφ_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Rφ t (z.1 + ω₀ * t) z.2.1 z.2.2) q‖ ≤ C_R * ε := by
      have htr := norm_iteratedFDeriv_comp_add_right (fun z : ℝ × ℝ × ℝ => Rφ t z.1 z.2.1 z.2.2)
        (ω₀ * t, 0, 0) q j
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at htr
      rw [htr, hq_eq]
      exact (hR_bd t ht j hj (q.1 + ω₀ * t, q.2.1, q.2.2) ⟨trivial, hq.2⟩).1
    have hRs_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Rs t (z.1 + ω₀ * t) z.2.1 z.2.2) q‖ ≤ C_R * ε := by
      have htr := norm_iteratedFDeriv_comp_add_right (fun z : ℝ × ℝ × ℝ => Rs t z.1 z.2.1 z.2.2)
        (ω₀ * t, 0, 0) q j
      simp only [Prod.fst_add, Prod.snd_add, add_zero] at htr
      rw [htr, hq_eq]
      exact (hR_bd t ht j hj (q.1 + ω₀ * t, q.2.1, q.2.2) ⟨trivial, hq.2⟩).2
    have h0_le : ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ × ℝ => (0 : ℝ)) q‖ = 0 := by
      cases j with
      | zero => simp
      | succ j' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j')]
    rw [h0_le] at h2
    exact h1.trans (max_le hRφ_le (h2.trans (max_le hRs_le (by positivity))))
  -- Bound V₃ derivatives by 1 + 2 * C_B on W₃ (1 ≤ j ≤ K + 1)
  let L_lin : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun q => (q.2.1, 0, 0)
        map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r a => by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_zero, RingHom.id_apply] }
      1 fun q => by
        rw [one_mul]
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.norm_def, Real.norm_eq_abs, abs_zero]
        exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (max_le (by positivity) (by positivity))
  have hL_norm : ‖L_lin‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hV₃_bd : ∀ q ∈ W₃, ∀ j, 1 ≤ j → j ≤ K + 1 → ‖iteratedFDeriv ℝ j V₃ q‖ ≤ 1 + 2 * C_B := by
    intro q hq j hj1 hjK
    have hsplit : V₃ = (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) + fun z => (Bφ z.2.1 z.2.2, Bs z.2.1 z.2.2, (0 : ℝ)) := by
      funext z; simp [V₃, L_lin]
    have hL_at : ContDiffAt ℝ ∞ (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q := L_lin.contDiff.contDiffAt
    have hBφ_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Bφ z.2.1 z.2.2) q :=
      (hBφ_cd.contDiffAt (hW₂_open.mem_nhds hq.2)).comp q contDiffAt_snd
    have hBs_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Bs z.2.1 z.2.2) q :=
      (hBs_cd.contDiffAt (hW₂_open.mem_nhds hq.2)).comp q contDiffAt_snd
    have hB_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => (Bφ z.2.1 z.2.2, Bs z.2.1 z.2.2, (0 : ℝ))) q :=
      hBφ_at.prodMk (hBs_at.prodMk contDiffAt_const)
    rw [hsplit, iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j)
      (hL_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)) (hB_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))]
    have hL1 : ‖iteratedFDeriv ℝ j (L_lin : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) q‖ ≤ 1 := by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero => rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; exact hL_norm
        | succ j'' => rw [iteratedFDeriv_ge_two_clm L_lin (by omega) q, norm_zero]; exact zero_le_one
    have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_right _ _
    have h1 := norm_iteratedFDeriv_prodMk_le hBφ_at (hBs_at.prodMk (contDiffAt_const (c := (0 : ℝ)))) j
    have h2 := norm_iteratedFDeriv_prodMk_le hBs_at (contDiffAt_const (c := (0 : ℝ))) j
    have hBφ_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Bφ z.2.1 z.2.2) q‖ ≤ C_B :=
      (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) hsnd_norm hW₂_open hBφ_cd hq.2 j).trans
        ((hB_bd j hjK q.2 hq.2).1.trans (by nlinarith [hCB, hη2_le1]))
    have hBs_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => Bs z.2.1 z.2.2) q‖ ≤ C_B :=
      (norm_iteratedFDeriv_comp_clm_le (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) hsnd_norm hW₂_open hBs_cd hq.2 j).trans
        ((hB_bd j hjK q.2 hq.2).2.trans (by nlinarith [hCB, hμ1]))
    rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, norm_zero] at h2
    have hB_le : ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ × ℝ => (Bφ z.2.1 z.2.2, Bs z.2.1 z.2.2, (0 : ℝ))) q‖ ≤ 2 * C_B :=
      h1.trans (max_le (by linarith) (h2.trans (max_le (by linarith) (by positivity))))
    exact (norm_add_le _ _).trans (add_le_add hL1 hB_le)
  have hW₁_bd : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ q ∈ W₃, ∀ j, 1 ≤ j → j ≤ K →
      ‖iteratedFDeriv ℝ j (W₁ t) q‖ ≤ 1 + 2 * C_B + C_R := by
    intro t ht q hq j hj1 hjK
    have hsplit : W₁ t = V₃ + fun z => W₁ t z - V₃ z := by funext z; simp
    have hV3_at : ContDiffAt ℝ ∞ V₃ q := hV₃_cd.contDiffAt (hW₃_open.mem_nhds hq)
    have hD_at : ContDiffAt ℝ ∞ (fun z => W₁ t z - V₃ z) q :=
      ((hW₁_cd t ht).sub hV₃_cd).contDiffAt (hW₃_open.mem_nhds hq)
    rw [hsplit, iteratedFDeriv_add_apply (𝕜 := ℝ) (i := j)
      (hV3_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞)) (hD_at.of_le (by simp : (j : WithTop ℕ∞) ≤ ∞))]
    have h1 := hV₃_bd q hq j hj1 (by omega)
    have h2 : ‖iteratedFDeriv ℝ j (fun z => W₁ t z - V₃ z) q‖ ≤ C_R :=
      (hW₁_diff_bd t ht q hq j hjK).trans (by nlinarith [hCR, hε1])
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- Apply flow_iteratedFDeriv_diff_bound to Ψ_aut vs Ψ_full on U₃!
  let τ_min : ℝ := min τ₃ τ₄
  have hτ_min : 0 < τ_min := lt_min hτ₃ hτ₄
  have hτ_le3 : τ_min ≤ τ₃ := min_le_left _ _
  have hτ_le4 : τ_min ≤ τ₄ := min_le_right _ _
  have hsub_τ : Ioo (-τ_min) (2 * Real.pi + τ_min) ×ˢ U₃ ⊆ Ioo (-τ₃) (2 * Real.pi + τ₃) ×ˢ U₃ :=
    fun r hr => ⟨⟨by linarith [hr.1.1, hτ_le3], by linarith [hr.1.2, hτ_le3]⟩, hr.2⟩
  have hsub_τ4 : Ioo (-τ_min) (2 * Real.pi + τ_min) ×ˢ U₃ ⊆ Ioo (-τ₄) (2 * Real.pi + τ₄) ×ˢ U₃ :=
    fun r hr => ⟨⟨by linarith [hr.1.1, hτ_le4], by linarith [hr.1.2, hτ_le4]⟩, hr.2⟩
  have hΨ_err := hCd_bd hW₃_open hW₃_conv hU₃_open hτ_min (by linarith : 2 * Real.pi < 2 * Real.pi + τ_min)
    (W₀ := fun _ => V₃) (W₁ := W₁) (ε := C_R * ε) (by positivity)
    (fun _ _ => hV₃_cd) hW₁_cd (fun _ _ q hq j hj1 hjK => hV₃_bd q hq j hj1 hjK) hW₁_bd hW₁_diff_bd
    (hΨ₃_cd.mono hsub_τ) (hΨ_full_cd.mono hsub_τ4) hΨ₃_0 hΨ_full_0
    (fun q hq t ht => hΨ₃_ode q hq t ⟨by linarith [ht.1, hτ₃], by linarith [ht.2, hτ₃]⟩)
    hΨ_full_ode
  -- Periodicity of Ψ_full on overlaps via forward Gronwall uniqueness!
  have hΨ_per_overlap : ∀ q ∈ U₃, (q.1 + 2 * Real.pi, q.2) ∈ U₃ → ∀ t ∈ Icc 0 (2 * Real.pi),
      Ψ_full t (q.1 + 2 * Real.pi, q.2) = ((Ψ_full t q).1 + 2 * Real.pi, (Ψ_full t q).2) := by
    intro q hq hq2 t ht
    let γ₁ : ℝ → ℝ × ℝ × ℝ := fun s => Ψ_full s (q.1 + 2 * Real.pi, q.2)
    let γ₂ : ℝ → ℝ × ℝ × ℝ := fun s => ((Ψ_full s q).1 + 2 * Real.pi, (Ψ_full s q).2)
    have hd2 : ∀ s ∈ Icc 0 (2 * Real.pi), HasDerivAt γ₂ (W₁ s (γ₂ s)) s := fun s hs => by
      have hd := hasDerivAt_prodMk ((hasDerivAt_fst (hΨ_full_ode q hq s hs).2).add_const (2 * Real.pi))
        (hasDerivAt_snd (hΨ_full_ode q hq s hs).2)
      have hW_eq : W₁ s (γ₂ s) = W₁ s (Ψ_full s q) := by
        dsimp only [W₁, γ₂]
        have harg : (Ψ_full s q).1 + 2 * Real.pi + ω₀ * s = ((Ψ_full s q).1 + ω₀ * s) + 2 * Real.pi := by ring
        rw [harg, hRφ_per, hRs_per]
      rwa [hW_eq]
    have hc1 : ContinuousOn γ₁ (Icc 0 (2 * Real.pi)) := fun s hs =>
      (hΨ_full_ode _ hq2 s hs).2.continuousAt.continuousWithinAt
    have hc2 : ContinuousOn γ₂ (Icc 0 (2 * Real.pi)) := fun s hs =>
      (hd2 s hs).continuousAt.continuousWithinAt
    have hle := norm_le_gronwallBound_of_norm_deriv_right_le (hc1.sub hc2)
      (fun s hs => ((hΨ_full_ode _ hq2 s (Ico_subset_Icc_self hs)).2.sub
        (hd2 s (Ico_subset_Icc_self hs))).hasDerivWithinAt)
      (by change ‖γ₁ 0 - γ₂ 0‖ ≤ 0; dsimp only [γ₁, γ₂]; rw [hΨ_full_0 _ hq2, hΨ_full_0 q hq, sub_self, norm_zero])
      (fun s hs => by
        have hs' := Ico_subset_Icc_self hs
        change ‖W₁ s (γ₁ s) - W₁ s (γ₂ s)‖ ≤ (1 + 2 * C_B + C_R) * ‖γ₁ s - γ₂ s‖ + 0
        rw [add_zero]
        have hmvt := norm_iteratedFDeriv_sub_le_of_convex hW₃_open hW₃_conv (hW₁_cd s hs') (j := 0)
          (y₁ := γ₁ s) (y₂ := γ₂ s)
          (fun y hy => hW₁_bd s hs' y hy 1 le_rfl hK)
          (hΨ_full_ode _ hq2 s hs').1 ⟨trivial, (hΨ_full_ode q hq s hs').1.2⟩
        have h0eq : ‖iteratedFDeriv ℝ 0 (W₁ s) (γ₁ s) - iteratedFDeriv ℝ 0 (W₁ s) (γ₂ s)‖ =
            ‖W₁ s (γ₁ s) - W₁ s (γ₂ s)‖ := by
          have heq : iteratedFDeriv ℝ 0 (W₁ s) (γ₁ s) - iteratedFDeriv ℝ 0 (W₁ s) (γ₂ s) =
              (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)).symm (W₁ s (γ₁ s) - W₁ s (γ₂ s)) := by
            apply ContinuousMultilinearMap.ext; intro v; simp [iteratedFDeriv_zero_apply]
          rw [heq, LinearIsometryEquiv.norm_map]
        rwa [h0eq] at hmvt)
      t ht
    simp only [gronwallBound_ε0, zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  -- Extend (X, S) to all x ∈ ℝ by 2π-periodicity!
  let X : ℝ → ℝ → ℝ → ℝ := fun x s c =>
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    (Ψ_full (2 * Real.pi) (x - m * (2 * Real.pi), s, c)).1 + 2 * Real.pi * ω₀ + m * (2 * Real.pi)
  let S : ℝ → ℝ → ℝ → ℝ := fun x s c =>
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    (Ψ_full (2 * Real.pi) (x - m * (2 * Real.pi), s, c)).2.1
  -- Show (X x s c, S x s c) agrees locally with shifted Ψ_full for ANY integer m with x - 2π m ∈ Ioo (-2π) (4π)!
  have hXS_shift : ∀ (m : ℤ) (x s c : ℝ), s ∈ U_s' → c ∈ U_c' →
      x - m * (2 * Real.pi) ∈ Ioo (-2 * Real.pi) (4 * Real.pi) →
      X x s c = (Ψ_full (2 * Real.pi) (x - m * (2 * Real.pi), s, c)).1 + 2 * Real.pi * ω₀ + m * (2 * Real.pi) ∧
      S x s c = (Ψ_full (2 * Real.pi) (x - m * (2 * Real.pi), s, c)).2.1 := by
    intro m x s c hs hc hx_in
    let m₀ : ℤ := ⌊x / (2 * Real.pi)⌋
    have hx₀_mem : x - m₀ * (2 * Real.pi) ∈ Ico 0 (2 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      constructor <;> linarith
    -- Possible values of m - m₀ ∈ {-1, 0, 1}!
    have hdiff_lo : -2 < (m₀ - m : ℤ) := by
      have h1 : (m₀ - m : ℝ) * (2 * Real.pi) > -2 * Real.pi - 2 * Real.pi := by
        linarith [hx_in.1, hx₀_mem.2]
      have h2 : (-2 : ℝ) < (m₀ - m : ℝ) := by nlinarith [h1, h2pi_pos]
      exact_mod_cast h2
    have hdiff_hi : (m₀ - m : ℤ) < 2 := by
      have h1 : (m₀ - m : ℝ) * (2 * Real.pi) < 4 * Real.pi := by
        linarith [hx_in.2, hx₀_mem.1]
      have h2 : (m₀ - m : ℝ) < (2 : ℝ) := by nlinarith [h1, h2pi_pos]
      exact_mod_cast h2
    have hcases : m = m₀ ∨ m = m₀ + 1 ∨ m = m₀ - 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · have h1 := hΨ_per_overlap (x - ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi), s, c)
        ⟨hx_in, hs, hc⟩
        ⟨by push_cast; constructor <;> linarith [hx₀_mem.1, hx₀_mem.2, h2pi_pos], hs, hc⟩
        (2 * Real.pi) (right_mem_Icc.mpr h2pi_pos.le)
      have harg : x - ((m₀ + 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi = x - m₀ * (2 * Real.pi) := by
        push_cast; ring
      rw [harg] at h1
      dsimp only [X, S]
      rw [h1]; push_cast; constructor <;> ring
    · have h1 := hΨ_per_overlap (x - m₀ * (2 * Real.pi), s, c)
        ⟨⟨by linarith [hx₀_mem.1, h2pi_pos], by linarith [hx₀_mem.2, h2pi_pos]⟩, hs, hc⟩
        ⟨by
          have : x - m₀ * (2 * Real.pi) + 2 * Real.pi = x - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
            push_cast; ring
          rwa [this], hs, hc⟩
        (2 * Real.pi) (right_mem_Icc.mpr h2pi_pos.le)
      have harg : x - m₀ * (2 * Real.pi) + 2 * Real.pi = x - ((m₀ - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg] at h1
      dsimp only [X, S]
      rw [h1]; push_cast; constructor <;> ring
  -- Verify all 5 conclusions!
  refine ⟨s_aut, X, S,
    fun s hs c hc => ⟨hs_aut0 s hs c hc, hs_aut_ode s hs c hc⟩,
    ?_, ?_, ?_, ?_⟩
  · -- 1. Exact ODE trajectory for every (x, s, c)
    intro x s hs c hc
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    let x' : ℝ := x - m * (2 * Real.pi)
    have hx'_mem : x' ∈ Ioo (-2 * Real.pi) (4 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      dsimp only [x']; constructor <;> linarith [h2pi_pos]
    have hq_in : (x', s, c) ∈ U₃ := ⟨hx'_mem, hs, hc⟩
    refine ⟨fun θ => (Ψ_full θ (x', s, c)).1 + ω₀ * θ + m * (2 * Real.pi),
      fun θ => (Ψ_full θ (x', s, c)).2.1,
      by dsimp only; rw [hΨ_full_0 _ hq_in]; dsimp only [x']; ring,
      by dsimp only; rw [hΨ_full_0 _ hq_in],
      by dsimp only [X, x']; ring,
      by dsimp only [S, x'],
      fun θ hθ => ?_⟩
    have hode := hΨ_full_ode _ hq_in θ hθ
    have hc_t : (Ψ_full θ (x', s, c)).2.2 = c := by
      have h0 := eq_zero_of_hasDerivAt_zero h2pi_pos.le
        (fun t ht => hasDerivAt_snd (hasDerivAt_snd (hΨ_full_ode _ hq_in t ht).2)) θ hθ
      rwa [hΨ_full_0 _ hq_in] at h0
    refine ⟨hode.1.2.1, ?_, ?_⟩
    · have hd1 : HasDerivAt (fun t => (Ψ_full t (x', s, c)).1 + ω₀ * t + m * (2 * Real.pi))
          (((Ψ_full θ (x', s, c)).2.1 + Bφ (Ψ_full θ (x', s, c)).2.1 (Ψ_full θ (x', s, c)).2.2 +
            Rφ θ ((Ψ_full θ (x', s, c)).1 + ω₀ * θ) (Ψ_full θ (x', s, c)).2.1 (Ψ_full θ (x', s, c)).2.2) + ω₀ * 1) θ :=
        ((hasDerivAt_fst hode.2).add ((hasDerivAt_id θ).const_mul ω₀)).add_const (m * (2 * Real.pi))
      have hper1 := periodic_2pi_add_int (f := fun v => Rφ θ v (Ψ_full θ (x', s, c)).2.1 c)
        (fun v => hRφ_per θ v _ c) ((Ψ_full θ (x', s, c)).1 + ω₀ * θ) m
      rw [hc_t, ← hper1] at hd1
      have hval : ω₀ + (Ψ_full θ (x', s, c)).2.1 + Bφ (Ψ_full θ (x', s, c)).2.1 c +
          Rφ θ ((Ψ_full θ (x', s, c)).1 + ω₀ * θ + ↑m * (2 * Real.pi)) (Ψ_full θ (x', s, c)).2.1 c =
          (Ψ_full θ (x', s, c)).2.1 + Bφ (Ψ_full θ (x', s, c)).2.1 c +
          Rφ θ ((Ψ_full θ (x', s, c)).1 + ω₀ * θ + ↑m * (2 * Real.pi)) (Ψ_full θ (x', s, c)).2.1 c + ω₀ * 1 := by ring
      dsimp only
      rwa [hval]
    · have hd2 := hasDerivAt_fst (hasDerivAt_snd hode.2)
      have hper2 := periodic_2pi_add_int (f := fun v => Rs θ v (Ψ_full θ (x', s, c)).2.1 c)
        (fun v => hRs_per θ v _ c) ((Ψ_full θ (x', s, c)).1 + ω₀ * θ) m
      dsimp only [W₁] at hd2
      rw [hc_t, ← hper2] at hd2
      exact hd2
  · -- 2. C^∞ smoothness of (X, S) on Set.univ ×ˢ (U_s' ×ˢ U_c')
    intro ⟨x, s, c⟩ ⟨_, hs, hc⟩
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    have hx_in : x - m * (2 * Real.pi) ∈ Ioo (-2 * Real.pi) (4 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      constructor <;> linarith [h2pi_pos]
    let V_loc : Set (ℝ × ℝ × ℝ) := Ioo (m * (2 * Real.pi) - 2 * Real.pi) (m * (2 * Real.pi) + 4 * Real.pi) ×ˢ (U_s' ×ˢ U_c')
    have hV_open : IsOpen V_loc := isOpen_Ioo.prod hU'_open
    have hp_in : (x, s, c) ∈ V_loc := ⟨⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩, hs, hc⟩
    have hloc_cd : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ × ℝ => ((Ψ_full (2 * Real.pi) (p.1 - m * (2 * Real.pi), p.2)).1 + 2 * Real.pi * ω₀ + m * (2 * Real.pi),
          (Ψ_full (2 * Real.pi) (p.1 - m * (2 * Real.pi), p.2)).2.1)) V_loc := by
      have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (2 * Real.pi, (p.1 - m * (2 * Real.pi), p.2))) V_loc :=
        contDiffOn_const.prodMk ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
      have hcomp := hΨ_full_cd.comp harg fun p hp =>
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
      exact (((contDiff_fst.comp_contDiffOn hcomp).add contDiffOn_const).add contDiffOn_const).prodMk
        (contDiff_fst.comp_contDiffOn (contDiff_snd.comp_contDiffOn hcomp))
    have hev : (fun p : ℝ × ℝ × ℝ => (X p.1 p.2.1 p.2.2, S p.1 p.2.1 p.2.2)) =ᶠ[𝓝 (x, s, c)]
        fun p : ℝ × ℝ × ℝ => ((Ψ_full (2 * Real.pi) (p.1 - m * (2 * Real.pi), p.2)).1 + 2 * Real.pi * ω₀ + m * (2 * Real.pi),
          (Ψ_full (2 * Real.pi) (p.1 - m * (2 * Real.pi), p.2)).2.1) := by
      filter_upwards [hV_open.mem_nhds hp_in] with p hp
      have h := hXS_shift m p.1 p.2.1 p.2.2 hp.2.1 hp.2.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
      exact Prod.ext h.1 h.2
    exact ((hloc_cd.contDiffAt (hV_open.mem_nhds hp_in)).congr_of_eventuallyEq hev).contDiffWithinAt
  · -- 3. Periodic lift: X (x + 2π) s c = X x s c + 2π ∧ S (x + 2π) s c = S x s c
    intro x s hs c hc
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    have hx_in : x - m * (2 * Real.pi) ∈ Ioo (-2 * Real.pi) (4 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      constructor <;> linarith [h2pi_pos]
    have hshift := hXS_shift (m + 1) (x + 2 * Real.pi) s c hs hc
      (by push_cast; constructor <;> linarith [hx_in.1, hx_in.2])
    have heq_arg : x + 2 * Real.pi - ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) = x - m * (2 * Real.pi) := by
      push_cast; ring
    rw [heq_arg] at hshift
    rw [hshift.1, hshift.2]
    dsimp only [X, S]
    push_cast; constructor <;> ring
  · -- 4. C^K perturbation error bound ‖D^k (e, f)‖ ≤ C_err * ε (INDEPENDENT of ω₀!)
    intro k hk ⟨x, s, c⟩ ⟨_, hs, hc⟩
    let m : ℤ := ⌊x / (2 * Real.pi)⌋
    have hx_in : x - m * (2 * Real.pi) ∈ Ioo (-2 * Real.pi) (4 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
      constructor <;> linarith [h2pi_pos]
    let V_loc : Set (ℝ × ℝ × ℝ) := Ioo (m * (2 * Real.pi) - 2 * Real.pi) (m * (2 * Real.pi) + 4 * Real.pi) ×ˢ (U_s' ×ˢ U_c')
    have hV_open : IsOpen V_loc := isOpen_Ioo.prod hU'_open
    have hp_in : (x, s, c) ∈ V_loc := ⟨⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩, hs, hc⟩
    have hev : (fun q : ℝ × ℝ × ℝ => (X q.1 q.2.1 q.2.2 - q.1 -
          (2 * Real.pi * ω₀ + ∫ θ in (0 : ℝ)..(2 * Real.pi), (s_aut θ q.2.1 q.2.2 + Bφ (s_aut θ q.2.1 q.2.2) q.2.2)),
        S q.1 q.2.1 q.2.2 - q.2.1 - μ * ((s_aut (2 * Real.pi) q.2.1 q.2.2 - q.2.1) / μ))) =ᶠ[𝓝 (x, s, c)]
        fun q : ℝ × ℝ × ℝ =>
          let z := (q.1 - m * (2 * Real.pi), q.2)
          ((Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).1,
            (Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).2.1) := by
      filter_upwards [hV_open.mem_nhds hp_in] with q hq
      have hq_shift : (q.1 - m * (2 * Real.pi), q.2) ∈ U₃ :=
        ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩
      have hXS := hXS_shift m q.1 q.2.1 q.2.2 hq.2.1 hq.2.2 hq_shift.1
      have haut_v := hΨ_aut_vals _ hq_shift
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sub, hXS.1, haut_v.1]; ring
      · simp only [Prod.snd_sub, Prod.fst_sub, hXS.2, haut_v.2]
        field_simp [ne_of_gt hμ]; ring
    rw [eventuallyEq_iteratedFDeriv hev k]
    -- Translate by (-m * 2π, 0, 0) using norm_iteratedFDeriv_comp_add_right!
    let g_diff : ℝ × ℝ × ℝ → ℝ × ℝ := fun z =>
      ((Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).1,
        (Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).2.1)
    have htr := norm_iteratedFDeriv_comp_add_right g_diff (-(m * (2 * Real.pi)), 0, 0) (x, s, c) k
    have hfun_eq : (fun q : ℝ × ℝ × ℝ =>
        let z := (q.1 - m * (2 * Real.pi), q.2)
        ((Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).1,
          (Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).2.1)) =
        fun q => g_diff (q + (-(m * (2 * Real.pi)), 0, 0)) := by
      funext ⟨x', s', c'⟩; dsimp only [g_diff]
      simp only [Prod.mk_add_mk, add_zero, sub_eq_add_neg]
    rw [hfun_eq, htr]
    have hpt : (x, s, c) + (-(m * (2 * Real.pi)), 0, 0) = (x - m * (2 * Real.pi), s, c) := by
      simp [sub_eq_add_neg]
    rw [hpt]
    have hpt_in : (x - m * (2 * Real.pi), s, c) ∈ U₃ := ⟨hx_in, hs, hc⟩
    have hdiff_at : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ => Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z)
        (x - m * (2 * Real.pi), s, c) :=
      ((hΨ_full_cd.mono hsub_τ4).sub (hΨ₃_cd.mono hsub_τ) |>.comp (contDiffOn_const.prodMk contDiffOn_id)
        fun z hz => ⟨⟨by linarith, by linarith⟩, hz⟩).contDiffAt (hU₃_open.mem_nhds hpt_in)
    have hproj1 := norm_iteratedFDeriv_fst_le hdiff_at k
    have hproj2 := (norm_iteratedFDeriv_fst_le (contDiffAt_snd.comp _ hdiff_at) k).trans
      (norm_iteratedFDeriv_snd_le hdiff_at k)
    have hpair := norm_iteratedFDeriv_prodMk_le (contDiffAt_fst.comp _ hdiff_at)
      (contDiffAt_fst.comp _ (contDiffAt_snd.comp _ hdiff_at)) k
    have hbd := hΨ_err k hk (2 * Real.pi) (right_mem_Icc.mpr h2pi_pos.le) _ hpt_in
    have hCerr_le : C_diff k * C_R ≤ C_err := by
      have hsum := Finset.single_le_sum (f := C_diff) (fun i _ => hCd_nn i)
        (Finset.mem_range.mpr (by omega : k < K + 1))
      dsimp only [C_err]
      have : C_diff k * C_R ≤ (∑ i ∈ Finset.range (K + 1), C_diff i) * C_R :=
        mul_le_mul_of_nonneg_right hsum hCR
      linarith
    calc ‖iteratedFDeriv ℝ k g_diff (x - m * (2 * Real.pi), s, c)‖
        ≤ max ‖iteratedFDeriv ℝ k (fun z => (Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).1) _‖
            ‖iteratedFDeriv ℝ k (fun z => (Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z).2.1) _‖ := hpair
      _ ≤ ‖iteratedFDeriv ℝ k (fun z => Ψ_full (2 * Real.pi) z - Ψ_aut (2 * Real.pi) z) _‖ :=
          max_le hproj1 hproj2
      _ ≤ C_diff k * (C_R * ε) := hbd
      _ = (C_diff k * C_R) * ε := by ring
      _ ≤ C_err * ε := mul_le_mul_of_nonneg_right hCerr_le hε

/-! ### 4. Part B (`§3 The two return maps`): Exact Inverse of a Repelling Strip Map -/

/-- Helper: inductive `C^K` derivative bound for a `C^∞` inverse `G` of `F` satisfying `F ∘ G = id`. -/
private lemma inverse_iteratedFDeriv_bound (K : ℕ) {C_s C_K : ℝ} (hCs : 1 ≤ C_s) (hCK : 1 ≤ C_K) :
    ∃ M : ℕ → ℝ, (∀ k, 1 ≤ M k) ∧
      ∀ {F G : ℝ × ℝ → ℝ × ℝ} {U V : Set (ℝ × ℝ)}
        (_hU : IsOpen U) (_hV : IsOpen V)
        (_hF_cd : ContDiffOn ℝ ∞ F U) (_hG_cd : ContDiffOn ℝ ∞ G V)
        (_hmaps : MapsTo G V U)
        (_hinv : ∀ y ∈ V, F (G y) = y)
        (_hgf_id : ∀ y ∈ V, (fderiv ℝ G y).comp (fderiv ℝ F (G y)) = ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (_hF_bd : ∀ k, 2 ≤ k → k ≤ K → ∀ x ∈ U, ‖iteratedFDeriv ℝ k F x‖ ≤ C_K)
        (_hG1_bd : ∀ y ∈ V, ‖fderiv ℝ G y‖ ≤ 2 + 2 * C_s),
        ∀ k, 1 ≤ k → k ≤ K → ∀ y ∈ V, ‖iteratedFDeriv ℝ k G y‖ ≤ M k := by
  classical
  induction K with
  | zero =>
    exact ⟨fun _ => 1, fun _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ k hk1 hk0 => by omega⟩
  | succ K ih =>
    obtain ⟨M_prev, hM_prev_ge1, hM_prev_bd⟩ := ih
    let k := K + 1
    let D_prev : ℝ := ∑ l ∈ Finset.range k, M_prev l + 1
    have hD_prev_ge1 : 1 ≤ D_prev := by
      have : 0 ≤ ∑ l ∈ Finset.range k, M_prev l := Finset.sum_nonneg fun l _ => by linarith [hM_prev_ge1 l]
      linarith
    let M_k : ℝ := max (2 + 2 * C_s)
      ((2 + 2 * C_s) * ((Fintype.card (OrderedFinpartition k) : ℝ) * C_K * D_prev ^ k))
    have hMk_ge1 : 1 ≤ M_k := le_trans (by linarith) (le_max_left _ _)
    refine ⟨fun i => if i ≤ K then M_prev i else M_k,
      fun i => by dsimp only; split_ifs; exact hM_prev_ge1 i; exact hMk_ge1, ?_⟩
    intro F G U V hU hV hF_cd hG_cd hmaps hinv hgf_id hF_bd hG1_bd i hi1 hiK y hy
    dsimp only
    split_ifs with hle
    · exact hM_prev_bd hU hV hF_cd hG_cd hmaps hinv hgf_id
        (fun j hj2 hjK x hx => hF_bd j hj2 (by omega) x hx) hG1_bd i hi1 hle y hy
    · have hik : i = k := by omega
      subst hik
      cases K with
      | zero =>
        rw [show k = 1 from rfl, norm_iteratedFDeriv_one]
        exact (hG1_bd y hy).trans (le_max_left _ _)
      | succ K' =>
        have hk2 : 2 ≤ k := by omega
        have hev : F ∘ G =ᶠ[𝓝 y] id := by
          filter_upwards [hV.mem_nhds hy] with z hz; exact hinv z hz
        have hFG_zero : iteratedFDeriv ℝ k (F ∘ G) y = 0 := by
          rw [eventuallyEq_iteratedFDeriv hev k]
          exact iteratedFDeriv_ge_two_clm (ContinuousLinearMap.id ℝ (ℝ × ℝ)) hk2 y
        have hF_at : ContDiffAt ℝ ∞ F (G y) := hF_cd.contDiffAt (hU.mem_nhds (hmaps hy))
        have hG_at : ContDiffAt ℝ ∞ G y := hG_cd.contDiffAt (hV.mem_nhds hy)
        have hsplit := iteratedFDeriv_comp_split_top hF_at hG_at (by omega : 1 ≤ k)
        rw [hFG_zero] at hsplit
        set S_rem : Finset (OrderedFinpartition k) :=
          Finset.univ.filter (fun c => c ≠ indiscretePartition k (by omega))
        have hGk_eq : iteratedFDeriv ℝ k G y =
            -(fderiv ℝ G y).compContinuousMultilinearMap
              (∑ c ∈ S_rem, (ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c) := by
          have hneg : (fderiv ℝ F (G y)).compContinuousMultilinearMap (iteratedFDeriv ℝ k G y) =
              -(∑ c ∈ S_rem, (ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c) :=
            eq_neg_of_add_eq_zero_left hsplit.symm
          have happ := congrArg (fun T => (fderiv ℝ G y).compContinuousMultilinearMap T) hneg
          have hlhs : (fderiv ℝ G y).compContinuousMultilinearMap
              ((fderiv ℝ F (G y)).compContinuousMultilinearMap (iteratedFDeriv ℝ k G y)) =
              iteratedFDeriv ℝ k G y := by
            apply ContinuousMultilinearMap.ext; intro v
            have h1 := congrFun (congrArg DFunLike.coe (hgf_id y hy)) (iteratedFDeriv ℝ k G y v)
            simpa only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using h1
          have hrhs : (fderiv ℝ G y).compContinuousMultilinearMap
              (-(∑ c ∈ S_rem, (ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c)) =
              -(fderiv ℝ G y).compContinuousMultilinearMap
                (∑ c ∈ S_rem, (ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c) := by
            apply ContinuousMultilinearMap.ext; intro v
            simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
              neg_apply, map_neg]
          rw [hlhs, hrhs] at happ
          exact happ
        rw [hGk_eq, norm_neg]
        refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
        have hprev := hM_prev_bd hU hV hF_cd hG_cd hmaps hinv hgf_id
          (fun j hj2 hjK x hx => hF_bd j hj2 (by omega) x hx) hG1_bd
        have hsum_le : ‖∑ c ∈ S_rem,
              (ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c‖ ≤
            (Fintype.card (OrderedFinpartition k) : ℝ) * C_K * D_prev ^ k := by
          refine (norm_sum_le S_rem _).trans ?_
          have hterm : ∀ c ∈ S_rem,
              ‖(ftaylorSeries ℝ F (G y)).compAlongOrderedFinpartition (ftaylorSeries ℝ G y) c‖ ≤
                C_K * D_prev ^ k := by
            intro c hc
            have ⟨hlen_ge2, hps_lt⟩ := ne_indiscretePartition_props (by omega : 1 ≤ k) (Finset.mem_filter.mp hc).2
            refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
            have h1 : ‖ftaylorSeries ℝ F (G y) c.length‖ ≤ C_K :=
              hF_bd c.length hlen_ge2 c.length_le (G y) (hmaps hy)
            have h2 : (∏ j : Fin c.length, ‖ftaylorSeries ℝ G y (c.partSize j)‖) ≤ D_prev ^ k := by
              calc ∏ j : Fin c.length, ‖ftaylorSeries ℝ G y (c.partSize j)‖
                  ≤ D_prev ^ Fintype.card (Fin c.length) :=
                    prod_norm_le_pow (by linarith) (fun _ => norm_nonneg _) (fun j => by
                      have hj_lt := hps_lt j
                      have hbd := hprev (c.partSize j) (c.partSize_pos j) (by omega) y hy
                      have hle : M_prev (c.partSize j) ≤ D_prev := by
                        have hsum := Finset.single_le_sum (f := M_prev)
                          (fun l _ => by linarith [hM_prev_ge1 l]) (Finset.mem_range.mpr hj_lt)
                        dsimp only [D_prev]; linarith
                      exact hbd.trans hle)
                _ = D_prev ^ c.length := by simp
                _ ≤ D_prev ^ k := pow_le_pow_right₀ hD_prev_ge1 c.length_le
            exact mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
          calc _ ≤ ∑ _c ∈ S_rem, C_K * D_prev ^ k := Finset.sum_le_sum hterm
            _ = (S_rem.card : ℝ) * (C_K * D_prev ^ k) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (Fintype.card (OrderedFinpartition k) : ℝ) * (C_K * D_prev ^ k) := by
                have hcard : (S_rem.card : ℝ) ≤ (Fintype.card (OrderedFinpartition k) : ℝ) := by
                  exact_mod_cast Finset.card_le_univ S_rem
                exact mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = (Fintype.card (OrderedFinpartition k) : ℝ) * C_K * D_prev ^ k := by ring
        exact (mul_le_mul (hG1_bd y hy) hsum_le (norm_nonneg _) (by positivity)).trans (le_max_right _ _)

/-- Helper: constructs the global `C^∞` inverse `(X_inv, S_inv)` of a repelling strip map `(X, S)`
on `ℝ × Ioo (a - δ') (b + δ')`, together with its periodicity, inverse identities, and explicit
inverse Jacobian formulas. -/
private lemma repelling_strip_inverse_smooth {a' a b b' μ b₀ B₀ ε C_s : ℝ}
    (hCs : 1 ≤ C_s) (ha' : a' < a) (hab : a < b) (hb' : b < b')
    (hμ : 0 < μ) (hb₀ : 0 < b₀) (hε : 0 ≤ ε) (hεCs : ε * (1 + C_s) ≤ b₀ * μ / 8) (hε4 : ε ≤ 1 / 4)
    {X S : ℝ → ℝ → ℝ}
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry S) (Set.univ ×ˢ Ioo a' b'))
    (hX_per : ∀ u s, X (u + 1) s = X u s + 1)
    (hS_per : ∀ u s, S (u + 1) s = S u s)
    (hJ_bd : ∀ u, ∀ s ∈ Ioo a' b',
      |pderivU (Function.uncurry X) (u, s) - 1| ≤ ε ∧
      |pderivU (Function.uncurry S) (u, s)| ≤ ε ∧
      |pderivS (Function.uncurry X) (u, s)| ≤ C_s ∧
      1 + b₀ * μ ≤ pderivS (Function.uncurry S) (u, s) ∧
      pderivS (Function.uncurry S) (u, s) ≤ 1 + B₀ * μ)
    (hout : ∀ u, S u a < a ∧ b < S u b) :
    ∃ δ' > (0 : ℝ), ∃ X_inv S_inv : ℝ → ℝ → ℝ,
      let F : ℝ × ℝ → ℝ × ℝ := fun p => (X p.1 p.2, S p.1 p.2)
      let F_inv : ℝ × ℝ → ℝ × ℝ := fun p => (X_inv p.1 p.2, S_inv p.1 p.2)
      let V_inv : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (a - δ') (b + δ')
      ContDiffOn ℝ ∞ F_inv V_inv ∧
      (∀ u, ∀ s ∈ Ioo (a - δ') (b + δ'),
        X_inv (u + 1) s = X_inv u s + 1 ∧ S_inv (u + 1) s = S_inv u s) ∧
      (∀ u, ∀ s ∈ Ioo (a - δ') (b + δ'), S_inv u s ∈ Ioo a b) ∧
      (∀ u, ∀ s ∈ Ioo (a - δ') (b + δ'),
        X (X_inv u s) (S_inv u s) = u ∧ S (X_inv u s) (S_inv u s) = s) ∧
      (∀ u, ∀ s ∈ Ioo a' b', S u s ∈ Ioo (a - δ') (b + δ') →
        X_inv (X u s) (S u s) = u ∧ S_inv (X u s) (S u s) = s) ∧
      (∀ y ∈ V_inv, (fderiv ℝ F_inv y).comp (fderiv ℝ F (F_inv y)) = ContinuousLinearMap.id ℝ (ℝ × ℝ)) ∧
      (∀ y ∈ V_inv,
        let x := F_inv y
        let Xu := pderivU (Function.uncurry X) x
        let Xs := pderivS (Function.uncurry X) x
        let Su := pderivU (Function.uncurry S) x
        let Ss := pderivS (Function.uncurry S) x
        let det := Xu * Ss - Xs * Su
        1 ≤ det ∧ (5 / 8) * Ss ≤ det ∧
        pderivU (Function.uncurry X_inv) y = Ss / det ∧
        pderivS (Function.uncurry X_inv) y = -Xs / det ∧
        pderivU (Function.uncurry S_inv) y = -Su / det ∧
        pderivS (Function.uncurry S_inv) y = Xu / det) := by
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hF_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (X p.1 p.2, S p.1 p.2)) (Set.univ ×ˢ Ioo a' b') :=
    hX_cd.prodMk hS_cd
  have ha_in : a ∈ Ioo a' b' := ⟨ha', hab.trans hb'⟩
  have hb_in : b ∈ Ioo a' b' := ⟨ha'.trans hab, hb'⟩
  have hSa_cont : Continuous (fun u => S u a) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hS_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, ha_in⟩)).continuousAt.comp
        (continuousAt_id.prodMk continuousAt_const)
  have hSb_cont : Continuous (fun u => S u b) :=
    continuous_iff_continuousAt.mpr fun u =>
      (hS_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hb_in⟩)).continuousAt.comp
        (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨u_a, _, hua_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hSa_cont.continuousOn
  obtain ⟨u_b, _, hub_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hSb_cont.continuousOn
  have hSa_le : ∀ u, S u a ≤ S u_a a := fun u => by
    let n : ℤ := ⌊u⌋
    have hmem : u - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le u), by have := Int.lt_floor_add_one u; linarith⟩
    have heq : S u a = S (u - n) a := by
      have h1 := periodic_add_int (f := fun v => S v a) (fun v => hS_per v a) (u - n) n
      rwa [sub_add_cancel] at h1
    rw [heq]; exact hua_max hmem
  have hSb_ge : ∀ u, S u_b b ≤ S u b := fun u => by
    let n : ℤ := ⌊u⌋
    have hmem : u - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le u), by have := Int.lt_floor_add_one u; linarith⟩
    have heq : S u b = S (u - n) b := by
      have h1 := periodic_add_int (f := fun v => S v b) (fun v => hS_per v b) (u - n) n
      rwa [sub_add_cancel] at h1
    rw [heq]; exact hub_min hmem
  let δ' : ℝ := min ((a - S u_a a) / 2) ((S u_b b - b) / 2)
  have hδ'_pos : 0 < δ' := lt_min (by linarith [(hout u_a).1]) (by linarith [(hout u_b).2])
  have hSa_lt : ∀ u, S u a < a - δ' := fun u => by
    have h1 := hSa_le u; have h2 : δ' ≤ (a - S u_a a) / 2 := min_le_left _ _; linarith [(hout u_a).1]
  have hSb_gt : ∀ u, b + δ' < S u b := fun u => by
    have h1 := hSb_ge u; have h2 : δ' ≤ (S u_b b - b) / 2 := min_le_right _ _; linarith [(hout u_b).2]
  have hX_u_mono : ∀ s ∈ Ioo a' b', ∀ {u₁ u₂ : ℝ}, u₁ ≤ u₂ → (3 / 4 : ℝ) * (u₂ - u₁) ≤ X u₂ s - X u₁ s := by
    intro s hs u₁ u₂ hu
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp
    · have hdiff : ∀ u : ℝ, DifferentiableAt ℝ (fun v => X v s) u := fun u =>
        (hasDerivAt_pderivU ((hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp))).differentiableAt
      obtain ⟨ξ, _, hslope⟩ := exists_deriv_eq_slope (fun v => X v s) hlt
        (fun u _ => (hdiff u).continuousAt.continuousWithinAt) (fun u _ => (hdiff u).differentiableWithinAt)
      have hd_ge : 3 / 4 ≤ deriv (fun v => X v s) ξ := by
        have h1 := (abs_le.mp (hJ_bd ξ s hs).1).1
        dsimp only [pderivU, Function.uncurry] at h1
        linarith
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      nlinarith [sub_pos.mpr hlt]
  have hX_surj : ∀ s ∈ Ioo a' b', Function.Surjective (fun u => X u s) := by
    intro s hs v
    have hcont : Continuous (fun u => X u s) := continuous_iff_continuousAt.mpr fun u =>
      (hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).continuousAt.comp
        (continuousAt_id.prodMk continuousAt_const)
    let R : ℝ := (|v - X 0 s| + 1) * 2
    have hR : 0 < R := by positivity
    have h2 : |v - X 0 s| ≤ (3 / 4) * R := by dsimp only [R]; linarith
    have hhi : v ≤ X R s := by
      have h1 := hX_u_mono s hs hR.le
      linarith [le_abs_self (v - X 0 s), h1, h2]
    have hlo : X (-R) s ≤ v := by
      have h1 := hX_u_mono s hs (show -R ≤ 0 by linarith)
      linarith [neg_abs_le (v - X 0 s), h1, h2]
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  let φ : ℝ → ℝ → ℝ := fun v s =>
    if hs : s ∈ Ioo a' b' then Function.surjInv (hX_surj s hs) v else 0
  have hX_φ : ∀ v, ∀ s ∈ Ioo a' b', X (φ v s) s = v := fun v s hs => by
    dsimp only [φ]; simp only [hs, ↓reduceDIte]; exact Function.surjInv_eq (hX_surj s hs) v
  have hφ_X : ∀ u, ∀ s ∈ Ioo a' b', φ (X u s) s = u := fun u s hs => by
    have hinj : Function.Injective (fun w => X w s) := by
      intro u₁ u₂ heq
      rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
      · have := hX_u_mono s hs hlt.le; linarith
      · rfl
      · have := hX_u_mono s hs hgt.le; linarith
    exact hinj (hX_φ (X u s) s hs)
  have hφ_v_lip : ∀ v₁ v₂, ∀ s ∈ Ioo a' b', |φ v₂ s - φ v₁ s| ≤ (4 / 3) * |v₂ - v₁| := by
    intro v₁ v₂ s hs
    rcases le_total (φ v₁ s) (φ v₂ s) with hle | hle
    · have h1 := hX_u_mono s hs hle
      rw [hX_φ v₁ s hs, hX_φ v₂ s hs] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith : 0 ≤ v₂ - v₁)]; linarith
    · have h1 := hX_u_mono s hs hle
      rw [hX_φ v₁ s hs, hX_φ v₂ s hs] at h1
      rw [abs_sub_comm (φ v₂ s) (φ v₁ s), abs_sub_comm v₂ v₁,
        abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (by linarith : 0 ≤ v₁ - v₂)]; linarith
  have hX_s_lip : ∀ u, ∀ s₁ ∈ Ioo a' b', ∀ s₂ ∈ Ioo a' b', |X u s₂ - X u s₁| ≤ C_s * |s₂ - s₁| := by
    intro u s₁ hs₁ s₂ hs₂
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => X u s) (s := Ioo a' b') (C := C_s)
      (fun s hs => (hasDerivAt_pderivS ((hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp))).differentiableAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        exact (hJ_bd u s hs).2.2.1)
      (convex_Ioo a' b') hs₁ hs₂
    simpa [Real.norm_eq_abs] using hmvt
  have hφ_s_lip : ∀ v, ∀ s₁ ∈ Ioo a' b', ∀ s₂ ∈ Ioo a' b', |φ v s₂ - φ v s₁| ≤ (4 / 3) * C_s * |s₂ - s₁| := by
    intro v s₁ hs₁ s₂ hs₂
    have hdiff : |X (φ v s₂) s₁ - X (φ v s₁) s₁| = |X (φ v s₂) s₁ - X (φ v s₂) s₂| := by
      rw [hX_φ v s₁ hs₁, hX_φ v s₂ hs₂]
    have h1 := hφ_v_lip (X (φ v s₁) s₁) (X (φ v s₂) s₁) s₁ hs₁
    rw [hφ_X _ s₁ hs₁, hφ_X _ s₁ hs₁, hdiff, abs_sub_comm (X (φ v s₂) s₁) (X (φ v s₂) s₂)] at h1
    have h2 := hX_s_lip (φ v s₂) s₁ hs₁ s₂ hs₂
    calc |φ v s₂ - φ v s₁| ≤ (4 / 3) * |X (φ v s₂) s₂ - X (φ v s₂) s₁| := h1
      _ ≤ (4 / 3) * (C_s * |s₂ - s₁|) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (4 / 3) * C_s * |s₂ - s₁| := by ring
  have hS_u_lip : ∀ u₁ u₂, ∀ s ∈ Ioo a' b', |S u₂ s - S u₁ s| ≤ ε * |u₂ - u₁| := by
    intro u₁ u₂ s hs
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun u => S u s) (s := Set.univ) (C := ε)
      (fun u _ => (hasDerivAt_pderivU ((hS_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp))).differentiableAt)
      (fun u _ => by
        rw [Real.norm_eq_abs]
        exact (hJ_bd u s hs).2.1)
      convex_univ (Set.mem_univ u₁) (Set.mem_univ u₂)
    simpa [Real.norm_eq_abs] using hmvt
  have hS_s_mono : ∀ u, ∀ s₁ ∈ Ioo a' b', ∀ s₂ ∈ Ioo a' b', s₁ ≤ s₂ →
      (1 + b₀ * μ) * (s₂ - s₁) ≤ S u s₂ - S u s₁ := by
    intro u s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hdiff : ∀ s ∈ Ioo a' b', DifferentiableAt ℝ (fun t => S u t) s := fun s hs =>
        (hasDerivAt_pderivS ((hS_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp))).differentiableAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun t => S u t) hlt
        (fun s hs => (hdiff s ⟨lt_of_lt_of_le hs₁.1 hs.1, lt_of_le_of_lt hs.2 hs₂.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => (hdiff s ⟨lt_trans hs₁.1 hs.1, lt_trans hs.2 hs₂.2⟩).differentiableWithinAt)
      have hξ_in : ξ ∈ Ioo a' b' := ⟨lt_trans hs₁.1 hξ.1, lt_trans hξ.2 hs₂.2⟩
      have hd_ge : 1 + b₀ * μ ≤ deriv (fun t => S u t) ξ := (hJ_bd u ξ hξ_in).2.2.2.1
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
      nlinarith [sub_pos.mpr hlt]
  have hg_mono : ∀ v, ∀ s₁ ∈ Ioo a' b', ∀ s₂ ∈ Ioo a' b', s₁ ≤ s₂ →
      (1 + (5 / 6) * b₀ * μ) * (s₂ - s₁) ≤ S (φ v s₂) s₂ - S (φ v s₁) s₁ := by
    intro v s₁ hs₁ s₂ hs₂ hle
    have hsplit : S (φ v s₂) s₂ - S (φ v s₁) s₁ =
        (S (φ v s₂) s₂ - S (φ v s₁) s₂) + (S (φ v s₁) s₂ - S (φ v s₁) s₁) := by ring
    rw [hsplit]
    have h1 := hS_u_lip (φ v s₁) (φ v s₂) s₂ hs₂
    have h2 := hφ_s_lip v s₁ hs₁ s₂ hs₂
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2
    have h3 := hS_s_mono (φ v s₁) s₁ hs₁ s₂ hs₂ hle
    have h4 : |S (φ v s₂) s₂ - S (φ v s₁) s₂| ≤ (4 / 3) * (ε * C_s) * (s₂ - s₁) := by
      calc _ ≤ ε * |φ v s₂ - φ v s₁| := h1
        _ ≤ ε * ((4 / 3) * C_s * (s₂ - s₁)) := mul_le_mul_of_nonneg_left h2 hε
        _ = (4 / 3) * (ε * C_s) * (s₂ - s₁) := by ring
    have h5 : (4 / 3) * (ε * C_s) ≤ (1 / 6) * b₀ * μ := by nlinarith [hεCs, hε]
    have h6 : (4 / 3) * (ε * C_s) * (s₂ - s₁) ≤ (1 / 6) * b₀ * μ * (s₂ - s₁) :=
      mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hle)
    linarith [(abs_le.mp h4).1]
  have hF_inj : ∀ u₁ u₂, ∀ s₁ ∈ Ioo a' b', ∀ s₂ ∈ Ioo a' b',
      X u₁ s₁ = X u₂ s₂ → S u₁ s₁ = S u₂ s₂ → u₁ = u₂ ∧ s₁ = s₂ := by
    intro u₁ u₂ s₁ hs₁ s₂ hs₂ hXeq hSeq
    set v := X u₁ s₁
    have hu₁ : u₁ = φ v s₁ := (hφ_X u₁ s₁ hs₁).symm
    have hu₂ : u₂ = φ v s₂ := by rw [hXeq]; exact (hφ_X u₂ s₂ hs₂).symm
    have hs_eq : s₁ = s₂ := by
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · have h1 := hg_mono v s₁ hs₁ s₂ hs₂ hlt.le
        rw [← hu₁, ← hu₂, hSeq, sub_self] at h1
        have hpos : 0 < (1 + 5 / 6 * b₀ * μ) * (s₂ - s₁) := mul_pos (by positivity) (sub_pos.mpr hlt)
        linarith
      · rfl
      · have h1 := hg_mono v s₂ hs₂ s₁ hs₁ hgt.le
        rw [← hu₁, ← hu₂, hSeq, sub_self] at h1
        have hpos : 0 < (1 + 5 / 6 * b₀ * μ) * (s₁ - s₂) := mul_pos (by positivity) (sub_pos.mpr hgt)
        linarith
    subst hs_eq
    exact ⟨by rw [hu₁, hu₂], rfl⟩
  have hex_inv : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'), ∃ s ∈ Ioo a b, S (φ v s) s = t := by
    intro v t ht
    have hφ_cont : ContinuousOn (fun s => φ v s) (Icc a b) := by
      rw [Metric.continuousOn_iff]
      intro s hs η' hη'
      let K := (4 / 3) * C_s + 1
      have hK_pos : 0 < K := by positivity
      refine ⟨η' / K, div_pos hη' hK_pos, fun s' hs' hdist => ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have h1 := hφ_s_lip v s ⟨lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
        s' ⟨lt_of_lt_of_le ha' hs'.1, lt_of_le_of_lt hs'.2 hb'⟩
      calc |φ v s' - φ v s| ≤ (4 / 3) * C_s * |s' - s| := h1
        _ ≤ K * |s' - s| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
        _ < K * (η' / K) := mul_lt_mul_of_pos_left hdist hK_pos
        _ = η' := mul_div_cancel₀ _ (ne_of_gt hK_pos)
    have hg_cont : ContinuousOn (fun s => S (φ v s) s) (Icc a b) :=
      hS_cd.continuousOn.comp (hφ_cont.prodMk continuousOn_id)
        fun s hs => ⟨trivial, lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
    have hlo : S (φ v a) a < t := (hSa_lt (φ v a)).trans ht.1
    have hhi : t < S (φ v b) b := ht.2.trans (hSb_gt (φ v b))
    obtain ⟨s, hs_mem, hgs⟩ := intermediate_value_Icc hab.le hg_cont ⟨hlo.le, hhi.le⟩
    have hsa : a < s := by
      rcases eq_or_lt_of_le hs_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hsb : s < b := by
      rcases eq_or_lt_of_le hs_mem.2 with rfl | hlt
      · linarith
      · exact hlt
    exact ⟨s, ⟨hsa, hsb⟩, hgs⟩
  let S_inv : ℝ → ℝ → ℝ := fun v t =>
    if ht : t ∈ Ioo (a - δ') (b + δ') then Classical.choose (hex_inv v t ht) else 0
  let X_inv : ℝ → ℝ → ℝ := fun v t => φ v (S_inv v t)
  have hS_inv_mem : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'), S_inv v t ∈ Ioo a b := fun v t ht => by
    dsimp only [S_inv]; simp only [ht, ↓reduceDIte]; exact (Classical.choose_spec (hex_inv v t ht)).1
  have hS_inv_Ioo : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'), S_inv v t ∈ Ioo a' b' := fun v t ht =>
    ⟨ha'.trans (hS_inv_mem v t ht).1, (hS_inv_mem v t ht).2.trans hb'⟩
  have hright_inv : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'),
      X (X_inv v t) (S_inv v t) = v ∧ S (X_inv v t) (S_inv v t) = t := fun v t ht => by
    refine ⟨hX_φ v (S_inv v t) (hS_inv_Ioo v t ht), ?_⟩
    dsimp only [X_inv, S_inv]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (hex_inv v t ht)).2
  have hleft_inv : ∀ u, ∀ s ∈ Ioo a' b', S u s ∈ Ioo (a - δ') (b + δ') →
      X_inv (X u s) (S u s) = u ∧ S_inv (X u s) (S u s) = s := fun u s hs hS_in => by
    have hr := hright_inv (X u s) (S u s) hS_in
    exact hF_inj _ u _ (hS_inv_Ioo _ _ hS_in) s hs hr.1 hr.2
  have hinv_per : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'),
      X_inv (v + 1) t = X_inv v t + 1 ∧ S_inv (v + 1) t = S_inv v t := fun v t ht => by
    have hr1 := hright_inv (v + 1) t ht
    have hr0 := hright_inv v t ht
    refine hF_inj _ (X_inv v t + 1) _ (hS_inv_Ioo (v + 1) t ht) _ (hS_inv_Ioo v t ht) ?_ ?_
    · rw [hr1.1, hX_per, hr0.1]
    · rw [hr1.2, hS_per, hr0.2]
  have hF_inv_cont : ContinuousOn (fun p : ℝ × ℝ => (X_inv p.1 p.2, S_inv p.1 p.2))
      (Set.univ ×ˢ Ioo (a - δ') (b + δ')) := by
    have hS_lip : ∀ v₁ v₂, ∀ t₁ ∈ Ioo (a - δ') (b + δ'), ∀ t₂ ∈ Ioo (a - δ') (b + δ'),
        |S_inv v₂ t₂ - S_inv v₁ t₁| ≤ |t₂ - t₁| + (4 / 3) * ε * |v₂ - v₁| := by
      intro v₁ v₂ t₁ ht₁ t₂ ht₂
      set s₁ := S_inv v₁ t₁
      set s₂ := S_inv v₂ t₂
      have hs₁ := hS_inv_Ioo v₁ t₁ ht₁
      have hs₂ := hS_inv_Ioo v₂ t₂ ht₂
      have hgt : (1 + (5 / 6) * b₀ * μ) * |s₂ - s₁| ≤ |S (φ v₂ s₂) s₂ - S (φ v₂ s₁) s₁| := by
        rcases le_total s₁ s₂ with hle | hle
        · have h1 := hg_mono v₂ s₁ hs₁ s₂ hs₂ hle
          have hnn : 0 ≤ S (φ v₂ s₂) s₂ - S (φ v₂ s₁) s₁ :=
            le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) h1
          rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
          exact h1
        · have h1 := hg_mono v₂ s₂ hs₂ s₁ hs₁ hle
          have hnn : 0 ≤ S (φ v₂ s₁) s₁ - S (φ v₂ s₂) s₂ :=
            le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hle)) h1
          rw [abs_sub_comm s₂ s₁, abs_sub_comm (S (φ v₂ s₂) s₂),
            abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
          exact h1
      have hsplit : S (φ v₂ s₂) s₂ - S (φ v₂ s₁) s₁ =
          (t₂ - t₁) + (S (φ v₁ s₁) s₁ - S (φ v₂ s₁) s₁) := by
        have hr1 : S (φ v₁ s₁) s₁ = t₁ := (hright_inv v₁ t₁ ht₁).2
        have hr2 : S (φ v₂ s₂) s₂ = t₂ := (hright_inv v₂ t₂ ht₂).2
        rw [hr1, hr2]; ring
      have h1 := hS_u_lip (φ v₂ s₁) (φ v₁ s₁) s₁ hs₁
      have h2 := hφ_v_lip v₂ v₁ s₁ hs₁
      rw [abs_sub_comm v₁ v₂] at h2
      have htri := abs_add_le (t₂ - t₁) (S (φ v₁ s₁) s₁ - S (φ v₂ s₁) s₁)
      rw [← hsplit] at htri
      have hmul : |S (φ v₁ s₁) s₁ - S (φ v₂ s₁) s₁| ≤ (4 / 3) * ε * |v₂ - v₁| := by
        calc _ ≤ ε * |φ v₁ s₁ - φ v₂ s₁| := h1
          _ ≤ ε * ((4 / 3) * |v₂ - v₁|) := mul_le_mul_of_nonneg_left h2 hε
          _ = (4 / 3) * ε * |v₂ - v₁| := by ring
      have hge1 : |s₂ - s₁| ≤ (1 + (5 / 6) * b₀ * μ) * |s₂ - s₁| := by
        have : 0 ≤ (5 / 6) * b₀ * μ * |s₂ - s₁| := by positivity
        linarith
      linarith
    have hX_lip : ∀ v₁ v₂, ∀ t₁ ∈ Ioo (a - δ') (b + δ'), ∀ t₂ ∈ Ioo (a - δ') (b + δ'),
        |X_inv v₂ t₂ - X_inv v₁ t₁| ≤ (4 / 3) * |v₂ - v₁| + (4 / 3) * C_s * (|t₂ - t₁| + (4 / 3) * ε * |v₂ - v₁|) := by
      intro v₁ v₂ t₁ ht₁ t₂ ht₂
      have hsplit : X_inv v₂ t₂ - X_inv v₁ t₁ =
          (φ v₂ (S_inv v₂ t₂) - φ v₂ (S_inv v₁ t₁)) + (φ v₂ (S_inv v₁ t₁) - φ v₁ (S_inv v₁ t₁)) := by
        dsimp only [X_inv]; ring
      rw [hsplit]
      have h1 := hφ_s_lip v₂ (S_inv v₁ t₁) (hS_inv_Ioo v₁ t₁ ht₁) (S_inv v₂ t₂) (hS_inv_Ioo v₂ t₂ ht₂)
      have h2 := hφ_v_lip v₁ v₂ (S_inv v₁ t₁) (hS_inv_Ioo v₁ t₁ ht₁)
      have h3 := hS_lip v₁ v₂ t₁ ht₁ t₂ ht₂
      have htri := abs_add_le (φ v₂ (S_inv v₂ t₂) - φ v₂ (S_inv v₁ t₁)) (φ v₂ (S_inv v₁ t₁) - φ v₁ (S_inv v₁ t₁))
      have h13 := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
      linarith
    rw [Metric.continuousOn_iff]
    intro ⟨v, t⟩ ⟨_, ht⟩ η' hη'
    let K_lip : ℝ := (4 / 3) + (4 / 3) * C_s * (1 + (4 / 3) * ε) + 2
    have hK_pos : 0 < K_lip := by positivity
    refine ⟨η' / K_lip, div_pos hη' hK_pos, fun ⟨v', t'⟩ ⟨_, ht'⟩ hdist => ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist ⊢
    have hv : |v' - v| < η' / K_lip := lt_of_le_of_lt (le_max_left _ _) hdist
    have ht_d : |t' - t| < η' / K_lip := lt_of_le_of_lt (le_max_right _ _) hdist
    refine max_lt ?_ ?_
    · have h1 := hX_lip v v' t ht t' ht'
      have h2 : (4 / 3) * |v' - v| + (4 / 3) * C_s * (|t' - t| + (4 / 3) * ε * |v' - v|) ≤
          K_lip * max |v' - v| |t' - t| := by
        have hv' : |v' - v| ≤ max |v' - v| |t' - t| := le_max_left _ _
        have ht'' : |t' - t| ≤ max |v' - v| |t' - t| := le_max_right _ _
        have h3 : (4 / 3) * C_s * (|t' - t| + (4 / 3) * ε * |v' - v|) ≤
            (4 / 3) * C_s * (1 + (4 / 3) * ε) * max |v' - v| |t' - t| := by
          have : |t' - t| + (4 / 3) * ε * |v' - v| ≤ (1 + (4 / 3) * ε) * max |v' - v| |t' - t| := by
            have : (4 / 3) * ε * |v' - v| ≤ (4 / 3) * ε * max |v' - v| |t' - t| :=
              mul_le_mul_of_nonneg_left hv' (by positivity)
            linarith
          calc _ ≤ (4 / 3) * C_s * ((1 + (4 / 3) * ε) * max |v' - v| |t' - t|) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
        have h4 : (4 / 3) * |v' - v| ≤ (4 / 3) * max |v' - v| |t' - t| :=
          mul_le_mul_of_nonneg_left hv' (by norm_num)
        dsimp only [K_lip]; nlinarith [le_max_left |v' - v| |t' - t|, abs_nonneg (v' - v)]
      have h3 : K_lip * max |v' - v| |t' - t| < K_lip * (η' / K_lip) :=
        mul_lt_mul_of_pos_left (max_lt hv ht_d) hK_pos
      rw [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at h3; linarith
    · have h1 := hS_lip v v' t ht t' ht'
      have h2 : |t' - t| + (4 / 3) * ε * |v' - v| ≤ K_lip * max |v' - v| |t' - t| := by
        have hv' : |v' - v| ≤ max |v' - v| |t' - t| := le_max_left _ _
        have ht'' : |t' - t| ≤ max |v' - v| |t' - t| := le_max_right _ _
        have h3 : (4 / 3) * ε * |v' - v| ≤ (4 / 3) * ε * max |v' - v| |t' - t| :=
          mul_le_mul_of_nonneg_left hv' (by positivity)
        have hK1 : 1 + (4 / 3) * ε ≤ K_lip := by dsimp only [K_lip]; nlinarith [hCs, hε]
        nlinarith [le_max_left |v' - v| |t' - t|, abs_nonneg (v' - v)]
      have h3 : K_lip * max |v' - v| |t' - t| < K_lip * (η' / K_lip) :=
        mul_lt_mul_of_pos_left (max_lt hv ht_d) hK_pos
      rw [mul_div_cancel₀ _ (ne_of_gt hK_pos)] at h3; linarith
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (X p.1 p.2, S p.1 p.2)
  let F_inv : ℝ × ℝ → ℝ × ℝ := fun p => (X_inv p.1 p.2, S_inv p.1 p.2)
  let V_inv : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (a - δ') (b + δ')
  have hV_inv_open : IsOpen V_inv := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hJ_equiv : ∀ x ∈ Set.univ ×ˢ Ioo a' b',
      let Xu := pderivU (Function.uncurry X) x
      let Xs := pderivS (Function.uncurry X) x
      let Su := pderivU (Function.uncurry S) x
      let Ss := pderivS (Function.uncurry S) x
      let det := Xu * Ss - Xs * Su
      1 ≤ det ∧ (5 / 8) * Ss ≤ det ∧
      ∃ L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
        HasStrictFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) x ∧
        (∀ w : ℝ × ℝ, L.symm w = ((Ss * w.1 - Xs * w.2) / det, (-Su * w.1 + Xu * w.2) / det)) := by
    intro ⟨u, s⟩ ⟨_, hs⟩
    set Xu := pderivU (Function.uncurry X) (u, s)
    set Xs := pderivS (Function.uncurry X) (u, s)
    set Su := pderivU (Function.uncurry S) (u, s)
    set Ss := pderivS (Function.uncurry S) (u, s)
    set det := Xu * Ss - Xs * Su
    have hjb := hJ_bd u s hs
    have hXu_lo : 1 - ε ≤ Xu := by linarith [(abs_le.mp hjb.1).1]
    have hXsSu : |Xs * Su| ≤ C_s * ε := by
      rw [abs_mul]; exact mul_le_mul hjb.2.2.1 hjb.2.1 (abs_nonneg _) (by linarith)
    have hdet_ge1 : 1 ≤ det := by
      have h1 : (1 - ε) * (1 + b₀ * μ) ≤ Xu * Ss := mul_le_mul hXu_lo hjb.2.2.2.1 (by positivity) (by linarith)
      have h2 : (1 - ε) * (1 + b₀ * μ) = 1 + b₀ * μ - ε - ε * (b₀ * μ) := by ring
      have h3 : ε * (b₀ * μ) ≤ (1 / 4) * (b₀ * μ) := mul_le_mul_of_nonneg_right hε4 (by positivity)
      have h4 : ε + C_s * ε ≤ b₀ * μ / 8 := by
        have hfac : ε + C_s * ε = ε * (1 + C_s) := by ring
        linarith [hεCs, hfac]
      have hbm : 0 ≤ b₀ * μ := by positivity
      dsimp only [det]; linarith [(abs_le.mp hXsSu).2, hbm]
    have hdet_Ss : (5 / 8) * Ss ≤ det := by
      have h1 : (3 / 4) * Ss ≤ Xu * Ss := mul_le_mul_of_nonneg_right (by linarith) (by linarith [hjb.2.2.2.1, mul_nonneg hb₀.le hμ.le])
      have h2 : C_s * ε ≤ (1 / 8) * Ss := by
        have : C_s * ε ≤ b₀ * μ / 8 := by nlinarith [hεCs, hε]
        linarith [hjb.2.2.2.1]
      linarith [(abs_le.mp hXsSu).2]
    have hdet_ne : det ≠ 0 := by linarith
    let L_fwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => (Xu * w.1 + Xs * w.2, Su * w.1 + Ss * w.2)
          map_add' := fun a b => by ext <;> simp <;> ring
          map_smul' := fun r a => by ext <;> simp <;> ring }
    let L_bwd : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => ((Ss * w.1 - Xs * w.2) / det, (-Su * w.1 + Xu * w.2) / det)
          map_add' := fun a b => by refine Prod.ext ?_ ?_ <;> (simp only [Prod.fst_add, Prod.snd_add]; ring)
          map_smul' := fun r a => by
            refine Prod.ext ?_ ?_ <;> (simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring) }
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      ContinuousLinearEquiv.ofContinuousLinearMap L_fwd L_bwd
        (by
          apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩
          refine Prod.ext ?_ ?_
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              L_fwd, L_bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            field_simp [hdet_ne]; dsimp only [det]; ring
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              L_fwd, L_bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            field_simp [hdet_ne]; dsimp only [det]; ring)
        (by
          apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩
          refine Prod.ext ?_ ?_
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              L_fwd, L_bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            field_simp [hdet_ne]; dsimp only [det]; ring
          · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
              L_fwd, L_bwd, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
            field_simp [hdet_ne]; dsimp only [det]; ring)
    have hF_at : ContDiffAt ℝ ∞ F (u, s) := hF_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)
    have hX_diff : DifferentiableAt ℝ (Function.uncurry X) (u, s) :=
      (hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp)
    have hS_diff : DifferentiableAt ℝ (Function.uncurry S) (u, s) :=
      (hS_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hs⟩)).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ F (u, s) = (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      have hfd := (hX_diff.hasFDerivAt.prodMk hS_diff.hasFDerivAt).fderiv
      rw [show F = fun p => (Function.uncurry X p, Function.uncurry S p) from rfl, hfd]
      apply ContinuousLinearMap.ext; rintro ⟨w₁, w₂⟩
      have hw : (w₁, w₂) = w₁ • ((1 : ℝ), (0 : ℝ)) + w₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      change (fderiv ℝ (Function.uncurry X) (u, s) (w₁, w₂), fderiv ℝ (Function.uncurry S) (u, s) (w₁, w₂)) =
        (Xu * w₁ + Xs * w₂, Su * w₁ + Ss * w₂)
      rw [hw, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, ← pderivU_eq_fderiv hX_diff, ← pderivS_eq_fderiv hX_diff,
        ← pderivU_eq_fderiv hS_diff, ← pderivS_eq_fderiv hS_diff]
      dsimp only [Xu, Xs, Su, Ss]; ext <;> ring
    have hfd_at : HasFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u, s) := by
      rw [← hfd_eq]; exact (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hstrict : HasStrictFDerivAt F (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u, s) :=
      hF_at.hasStrictFDerivAt hfd_at (by simp)
    exact ⟨hdet_ge1, hdet_Ss, L, hstrict, fun _ => rfl⟩
  have hloc : ∀ y ∈ V_inv, ContDiffAt ℝ ∞ F_inv y ∧
      (fderiv ℝ F_inv y).comp (fderiv ℝ F (F_inv y)) = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧
      let x := F_inv y
      let Xu := pderivU (Function.uncurry X) x
      let Xs := pderivS (Function.uncurry X) x
      let Su := pderivU (Function.uncurry S) x
      let Ss := pderivS (Function.uncurry S) x
      let det := Xu * Ss - Xs * Su
      1 ≤ det ∧ (5 / 8) * Ss ≤ det ∧
      pderivU (Function.uncurry X_inv) y = Ss / det ∧
      pderivS (Function.uncurry X_inv) y = -Xs / det ∧
      pderivU (Function.uncurry S_inv) y = -Su / det ∧
      pderivS (Function.uncurry S_inv) y = Xu / det := by
    intro y hy
    set x := F_inv y
    have hx_in : x ∈ Set.univ ×ˢ Ioo a' b' := ⟨trivial, hS_inv_Ioo y.1 y.2 hy.2⟩
    have hFx : F x = y := Prod.ext (hright_inv y.1 y.2 hy.2).1 (hright_inv y.1 y.2 hy.2).2
    obtain ⟨hdet_ge1, hdet_Ss, L, hstrict, hLsymm⟩ := hJ_equiv x hx_in
    have hF_at : ContDiffAt ℝ ∞ F x := hF_cd.contDiffAt (hU_open.mem_nhds hx_in)
    have hloc_cd : ContDiffAt ℝ ∞ (hstrict.localInverse F L x) y := by
      have h1 := hF_at.to_localInverse (f' := L) hstrict.hasFDerivAt (by simp)
      rw [hFx] at h1
      exact h1
    have hleft_ev := hstrict.eventually_left_inverse
    have hcont_at : ContinuousAt F_inv y := hF_inv_cont.continuousAt (hV_inv_open.mem_nhds hy)
    have hpre := hcont_at.tendsto.eventually hleft_ev
    have hev : F_inv =ᶠ[𝓝 y] hstrict.localInverse F L x := by
      filter_upwards [hV_inv_open.mem_nhds hy, hpre] with z hz hz_left
      have hFz : F (F_inv z) = z := Prod.ext (hright_inv z.1 z.2 hz.2).1 (hright_inv z.1 z.2 hz.2).2
      rw [hFz] at hz_left
      exact hz_left.symm
    have hcd_y : ContDiffAt ℝ ∞ F_inv y := hloc_cd.congr_of_eventuallyEq hev
    have hfd_y : HasFDerivAt F_inv (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) y := by
      have h1 := (hstrict.to_localInverse).hasFDerivAt
      rw [hFx] at h1
      exact h1.congr_of_eventuallyEq hev
    have hgf_y : (fderiv ℝ F_inv y).comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [hfd_y.fderiv, hstrict.hasFDerivAt.fderiv]
      apply ContinuousLinearMap.ext; intro v
      exact L.symm_apply_apply v
    have hX_inv_d : DifferentiableAt ℝ (Function.uncurry X_inv) y :=
      (contDiffAt_fst.comp y hcd_y).differentiableAt (by simp)
    have hS_inv_d : DifferentiableAt ℝ (Function.uncurry S_inv) y :=
      (contDiffAt_snd.comp y hcd_y).differentiableAt (by simp)
    have hfd_Xinv : fderiv ℝ (Function.uncurry X_inv) y =
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp y hfd_y).fderiv
    have hfd_Sinv : fderiv ℝ (Function.uncurry S_inv) y =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.symm : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp y hfd_y).fderiv
    refine ⟨hcd_y, hgf_y, hdet_ge1, hdet_Ss, ?_, ?_, ?_, ?_⟩
    · rw [pderivU_eq_fderiv hX_inv_d, hfd_Xinv]
      simpa using congrArg Prod.fst (hLsymm (1, 0))
    · rw [pderivS_eq_fderiv hX_inv_d, hfd_Xinv]
      simpa using congrArg Prod.fst (hLsymm (0, 1))
    · rw [pderivU_eq_fderiv hS_inv_d, hfd_Sinv]
      simpa using congrArg Prod.snd (hLsymm (1, 0))
    · rw [pderivS_eq_fderiv hS_inv_d, hfd_Sinv]
      simpa using congrArg Prod.snd (hLsymm (0, 1))
  exact ⟨δ', hδ'_pos, X_inv, S_inv,
    fun y hy => (hloc y hy).1.contDiffWithinAt,
    hinv_per, hS_inv_mem, hright_inv, hleft_inv,
    fun y hy => (hloc y hy).2.1,
    fun y hy => (hloc y hy).2.2⟩

/-- **Part B — Exact Inverse of a Repelling `2π`-Return Map (`repelling_strip_inverse`):**
Given a `C^∞` `1`-periodic strip map `(X, S)` on `ℝ × Ioo a' b'` (`a' < a < b < b'`) that expands
radially across `Icc a b` (`1 + b₀ μ ≤ ∂_s S ≤ 1 + B₀ μ`, `S(u, a) < a`, `b < S(u, b)`),
there exist `δ' > 0` and a unique `C^∞` inverse `(X_inv, S_inv)` on `ℝ × Ioo (a - δ') (b + δ')`
satisfying:
1. `1`-periodicity: `X_inv (u + 1) s = X_inv u s + 1` and `S_inv (u + 1) s = S_inv u s`,
2. Exact inverse identities on `ℝ × Icc a b` and strict inward mapping `S_inv v t ∈ Ioo a b`,
3. Explicit Jacobian bounds on `ℝ × Icc a b`:
   `|∂_u X_inv - 1| ≤ 4 * (1 + C_s) * ε`, `|∂_u S_inv| ≤ 2 * ε`, `|∂_s X_inv| ≤ 2 * C_s`,
   `1 / (1 + 2 * B₀ * μ) ≤ ∂_s S_inv ≤ 1 - (b₀ / 2) * μ`,
4. Uniform `C^K` derivative bounds on `(X_inv - u, S_inv - s)` with constant `C'_K` depending
   ONLY on `K, C_s, C_K`! -/
theorem repelling_strip_inverse (K : ℕ) {C_s C_K : ℝ} (hCs : 1 ≤ C_s) (hCK : 1 ≤ C_K) :
    ∃ C'_K > (0 : ℝ),
      ∀ {a' a b b' μ b₀ B₀ ε : ℝ},
        a' < a → a < b → b < b' →
        0 < μ → μ ≤ 1 → 0 < b₀ → b₀ ≤ B₀ → b₀ * μ ≤ 1 / 2 →
        0 ≤ ε → ε * (1 + C_s) ≤ b₀ * μ / 8 → ε ≤ 1 / 4 →
        ∀ {X S : ℝ → ℝ → ℝ},
          ContDiffOn ℝ ∞ (Function.uncurry X) (Set.univ ×ˢ Ioo a' b') →
          ContDiffOn ℝ ∞ (Function.uncurry S) (Set.univ ×ˢ Ioo a' b') →
          (∀ u s, X (u + 1) s = X u s + 1) →
          (∀ u s, S (u + 1) s = S u s) →
          (∀ u, ∀ s ∈ Ioo a' b',
            |pderivU (Function.uncurry X) (u, s) - 1| ≤ ε ∧
            |pderivU (Function.uncurry S) (u, s)| ≤ ε ∧
            |pderivS (Function.uncurry X) (u, s)| ≤ C_s ∧
            1 + b₀ * μ ≤ pderivS (Function.uncurry S) (u, s) ∧
            pderivS (Function.uncurry S) (u, s) ≤ 1 + B₀ * μ) →
          (∀ u, S u a < a ∧ b < S u b) →
          (∀ k, 2 ≤ k → k ≤ K → ∀ u, ∀ s ∈ Ioo a' b',
            ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => (X p.1 p.2, S p.1 p.2)) (u, s)‖ ≤ C_K) →
          (∀ u, ∀ s ∈ Icc a b, |X u s - u| ≤ C_K ∧ |S u s - s| ≤ C_K) →
          ∃ δ' > (0 : ℝ), ∃ X_inv S_inv : ℝ → ℝ → ℝ,
            ContDiffOn ℝ ∞ (Function.uncurry X_inv) (Set.univ ×ˢ Ioo (a - δ') (b + δ')) ∧
            ContDiffOn ℝ ∞ (Function.uncurry S_inv) (Set.univ ×ˢ Ioo (a - δ') (b + δ')) ∧
            (∀ u, ∀ s ∈ Ioo (a - δ') (b + δ'),
              X_inv (u + 1) s = X_inv u s + 1 ∧ S_inv (u + 1) s = S_inv u s) ∧
            (∀ u, ∀ s ∈ Icc a b, S_inv u s ∈ Ioo a b) ∧
            (∀ u, ∀ s ∈ Icc a b,
              X (X_inv u s) (S_inv u s) = u ∧ S (X_inv u s) (S_inv u s) = s) ∧
            (∀ u, ∀ s ∈ Ioo a' b', S u s ∈ Icc a b →
              X_inv (X u s) (S u s) = u ∧ S_inv (X u s) (S u s) = s) ∧
            (∀ u, ∀ s ∈ Icc a b,
              |pderivU (Function.uncurry X_inv) (u, s) - 1| ≤ 4 * (1 + C_s) * ε ∧
              |pderivU (Function.uncurry S_inv) (u, s)| ≤ 2 * ε ∧
              |pderivS (Function.uncurry X_inv) (u, s)| ≤ 2 * C_s ∧
              1 / (1 + 2 * B₀ * μ) ≤ pderivS (Function.uncurry S_inv) (u, s) ∧
              pderivS (Function.uncurry S_inv) (u, s) ≤ 1 - (b₀ / 2) * μ) ∧
            (∀ k ≤ K, ∀ u, ∀ s ∈ Icc a b,
              ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => (X_inv p.1 p.2 - p.1, S_inv p.1 p.2 - p.2)) (u, s)‖ ≤ C'_K) ∧
            (∀ p q, p + q ≤ K → ∀ u, ∀ s ∈ Icc a b,
              |iterPDeriv p q (fun r : ℝ × ℝ => X_inv r.1 r.2 - r.1) (u, s)| ≤ C'_K ∧
              |iterPDeriv p q (fun r : ℝ × ℝ => S_inv r.1 r.2 - r.2) (u, s)| ≤ C'_K) := by
  obtain ⟨M_inv, hM_inv_ge1, hM_inv_bd⟩ := inverse_iteratedFDeriv_bound K hCs hCK
  let C'_K : ℝ := (∑ k ∈ Finset.range (K + 1), M_inv k) + C_K + 3 + 2 * C_s
  have hC'K_pos : 0 < C'_K := by
    have : 0 ≤ ∑ k ∈ Finset.range (K + 1), M_inv k := Finset.sum_nonneg fun k _ => by linarith [hM_inv_ge1 k]
    linarith
  refine ⟨C'_K, hC'K_pos, ?_⟩
  intro a' a b b' μ b₀ B₀ ε ha' hab hb' hμ _hμ1 hb₀ hB₀ hb₀μ hε hεCs hε4 X S
    hX_cd hS_cd hX_per hS_per hJ_bd hout hF_higher hF_zero
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hF_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (X p.1 p.2, S p.1 p.2)) (Set.univ ×ˢ Ioo a' b') :=
    hX_cd.prodMk hS_cd
  obtain ⟨δ', hδ'_pos, X_inv, S_inv, hF_inv_cd, hinv_per, hS_inv_mem, hright_inv, hleft_inv,
      hgf_id, hJ_formulas⟩ :=
    repelling_strip_inverse_smooth hCs ha' hab hb' hμ hb₀ hε hεCs hε4
      hX_cd hS_cd hX_per hS_per hJ_bd hout
  let F : ℝ × ℝ → ℝ × ℝ := fun p => (X p.1 p.2, S p.1 p.2)
  let F_inv : ℝ × ℝ → ℝ × ℝ := fun p => (X_inv p.1 p.2, S_inv p.1 p.2)
  let V_inv : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo (a - δ') (b + δ')
  have hV_inv_open : IsOpen V_inv := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hS_inv_Ioo : ∀ v, ∀ t ∈ Ioo (a - δ') (b + δ'), S_inv v t ∈ Ioo a' b' := fun v t ht =>
    ⟨ha'.trans (hS_inv_mem v t ht).1, (hS_inv_mem v t ht).2.trans hb'⟩
  -- Explicit Jacobian bounds on ℝ × Ioo (a - δ') (b + δ')!
  have hjac_bounds : ∀ y ∈ V_inv,
      |pderivU (Function.uncurry X_inv) y - 1| ≤ 4 * (1 + C_s) * ε ∧
      |pderivU (Function.uncurry S_inv) y| ≤ 2 * ε ∧
      |pderivS (Function.uncurry X_inv) y| ≤ 2 * C_s ∧
      1 / (1 + 2 * B₀ * μ) ≤ pderivS (Function.uncurry S_inv) y ∧
      pderivS (Function.uncurry S_inv) y ≤ 1 - (b₀ / 2) * μ := by
    intro y hy
    set x := F_inv y
    have hx_in : x ∈ Set.univ ×ˢ Ioo a' b' := ⟨trivial, hS_inv_Ioo y.1 y.2 hy.2⟩
    obtain ⟨hdet_ge1, hdet_Ss, hXu_inv, hXs_inv, hSu_inv, hSs_inv⟩ := hJ_formulas y hy
    set Xu := pderivU (Function.uncurry X) x
    set Xs := pderivS (Function.uncurry X) x
    set Su := pderivU (Function.uncurry S) x
    set Ss := pderivS (Function.uncurry S) x
    set det := Xu * Ss - Xs * Su
    have hjb := hJ_bd x.1 x.2 hx_in.2
    have hdet_pos : 0 < det := by linarith
    have hXu_lo : 3 / 4 ≤ Xu := by linarith [(abs_le.mp hjb.1).1]
    have hXu_pos : 0 < Xu := by linarith
    have hXsSu : |Xs * Su| ≤ C_s * ε := by
      rw [abs_mul]; exact mul_le_mul hjb.2.2.1 hjb.2.1 (abs_nonneg _) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hXu_inv]
      have hrew : Ss / det - 1 = (Ss * (1 - Xu) + Xs * Su) / det := by
        rw [div_sub_one (ne_of_gt hdet_pos)]
        congr 1; dsimp only [det]; ring
      rw [hrew, abs_div, abs_of_pos hdet_pos]
      have hSs_div : Ss / det ≤ 8 / 5 := (div_le_iff₀ hdet_pos).mpr (by linarith)
      have h1 : |Ss * (1 - Xu) + Xs * Su| ≤ Ss * ε + C_s * ε := by
        have htri := abs_add_le (Ss * (1 - Xu)) (Xs * Su)
        have hm : |Ss * (1 - Xu)| ≤ Ss * ε := by
          rw [abs_mul, abs_of_pos (by linarith [hjb.2.2.2.1, mul_nonneg hb₀.le hμ.le]), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left hjb.1 (by linarith [hjb.2.2.2.1, mul_nonneg hb₀.le hμ.le])
        linarith
      calc |Ss * (1 - Xu) + Xs * Su| / det
          ≤ (Ss * ε + C_s * ε) / det := div_le_div_of_nonneg_right h1 hdet_pos.le
        _ = (Ss / det) * ε + (C_s * ε) / det := by ring
        _ ≤ (8 / 5) * ε + C_s * ε := by
            have hdiv1 : (C_s * ε) / det ≤ C_s * ε := div_le_self (by positivity) hdet_ge1
            have hdiv2 : (Ss / det) * ε ≤ (8 / 5) * ε := mul_le_mul_of_nonneg_right hSs_div hε
            linarith
        _ ≤ 4 * (1 + C_s) * ε := by nlinarith [hε, hCs]
    · rw [hSu_inv, abs_div, abs_neg, abs_of_pos hdet_pos]
      exact (div_le_self (abs_nonneg _) hdet_ge1).trans (by linarith [hjb.2.1])
    · rw [hXs_inv, abs_div, abs_neg, abs_of_pos hdet_pos]
      exact (div_le_self (abs_nonneg _) hdet_ge1).trans (by linarith [hjb.2.2.1])
    · rw [hSs_inv]
      have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hb₀ hB₀
      have hdet_hi : det ≤ Xu * (1 + 2 * B₀ * μ) := by
        have h1 : Xu * Ss ≤ Xu * (1 + B₀ * μ) := mul_le_mul_of_nonneg_left hjb.2.2.2.2 hXu_pos.le
        have h2 : C_s * ε ≤ Xu * (B₀ * μ) := by
          have ha : C_s * ε ≤ b₀ * μ / 8 := by nlinarith [hεCs, hε]
          have hb : b₀ * μ ≤ B₀ * μ := mul_le_mul_of_nonneg_right hB₀ hμ.le
          have hBm : 0 ≤ B₀ * μ := by positivity
          nlinarith [ha, hb, hXu_lo, hBm]
        dsimp only [det]; linarith [(abs_le.mp hXsSu).1]
      rw [div_le_div_iff₀ (by positivity) hdet_pos, one_mul]
      exact hdet_hi
    · rw [hSs_inv]
      have hdet_lo : Xu * (1 + (5 / 6) * b₀ * μ) ≤ det := by
        have h1 : Xu * (1 + b₀ * μ) ≤ Xu * Ss := mul_le_mul_of_nonneg_left hjb.2.2.2.1 hXu_pos.le
        have h2 : C_s * ε ≤ Xu * ((1 / 6) * b₀ * μ) := by
          have ha : C_s * ε ≤ b₀ * μ / 8 := by nlinarith [hεCs, hε]
          have hbm : 0 ≤ b₀ * μ := by positivity
          nlinarith [ha, hXu_lo, hbm]
        dsimp only [det]; linarith [(abs_le.mp hXsSu).2]
      have h1_b : 0 < 1 - (b₀ / 2) * μ := by linarith
      have hprod : (1 - (b₀ / 2) * μ) * (1 + (5 / 6) * b₀ * μ) ≥ 1 := by
        have : (1 - (b₀ / 2) * μ) * (1 + (5 / 6) * b₀ * μ) = 1 + (b₀ * μ) * (1 / 3 - (5 / 12) * (b₀ * μ)) := by ring
        rw [this]
        have : 0 ≤ (b₀ * μ) * (1 / 3 - (5 / 12) * (b₀ * μ)) := mul_nonneg (by positivity) (by linarith)
        linarith
      rw [div_le_iff₀ hdet_pos]
      have : Xu ≤ (1 - (b₀ / 2) * μ) * (Xu * (1 + (5 / 6) * b₀ * μ)) := by
        calc Xu = 1 * Xu := (one_mul _).symm
          _ ≤ ((1 - (b₀ / 2) * μ) * (1 + (5 / 6) * b₀ * μ)) * Xu :=
              mul_le_mul_of_nonneg_right hprod hXu_pos.le
          _ = (1 - (b₀ / 2) * μ) * (Xu * (1 + (5 / 6) * b₀ * μ)) := by ring
      exact this.trans (mul_le_mul_of_nonneg_left hdet_lo h1_b.le)
  -- Uniform C^K bounds on F_inv - id via inverse_iteratedFDeriv_bound!
  have hG1_bd : ∀ y ∈ V_inv, ‖fderiv ℝ F_inv y‖ ≤ 2 + 2 * C_s := by
    intro y hy
    have hjb := hjac_bounds y hy
    have hX_d : DifferentiableAt ℝ (Function.uncurry X_inv) y :=
      ((contDiff_fst.comp_contDiffOn hF_inv_cd).contDiffAt (hV_inv_open.mem_nhds hy)).differentiableAt (by simp)
    have hS_d : DifferentiableAt ℝ (Function.uncurry S_inv) y :=
      ((contDiff_snd.comp_contDiffOn hF_inv_cd).contDiffAt (hV_inv_open.mem_nhds hy)).differentiableAt (by simp)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨w₁, w₂⟩ => ?_
    have hfd := (hX_d.hasFDerivAt.prodMk hS_d.hasFDerivAt).fderiv
    have hw : (w₁, w₂) = w₁ • ((1 : ℝ), (0 : ℝ)) + w₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [show F_inv = fun p => (Function.uncurry X_inv p, Function.uncurry S_inv p) from rfl, hfd]
    change ‖(fderiv ℝ (Function.uncurry X_inv) y (w₁, w₂), fderiv ℝ (Function.uncurry S_inv) y (w₁, w₂))‖ ≤
      (2 + 2 * C_s) * ‖(w₁, w₂)‖
    rw [hw, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← pderivU_eq_fderiv hX_d, ← pderivS_eq_fderiv hX_d,
      ← pderivU_eq_fderiv hS_d, ← pderivS_eq_fderiv hS_d, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, ← hw]
    have hw1 : |w₁| ≤ ‖(w₁, w₂)‖ := le_max_left _ _
    have hw2 : |w₂| ≤ ‖(w₁, w₂)‖ := le_max_right _ _
    have hXu1 : |pderivU (Function.uncurry X_inv) y| ≤ 2 := by
      have : 4 * (1 + C_s) * ε ≤ 1 := by nlinarith [hεCs, hb₀μ]
      have := abs_le.mp hjb.1; rw [abs_le]; constructor <;> linarith
    have hSs1 : |pderivS (Function.uncurry S_inv) y| ≤ 1 := by
      have hB₀_pos : 0 < B₀ := lt_of_lt_of_le hb₀ hB₀
      have hpos : 0 < 1 / (1 + 2 * B₀ * μ) := by positivity
      rw [abs_le]; constructor <;> linarith [hjb.2.2.2.1, hjb.2.2.2.2, mul_nonneg hb₀.le hμ.le]
    refine max_le ?_ ?_
    · calc |w₁ * pderivU (Function.uncurry X_inv) y + w₂ * pderivS (Function.uncurry X_inv) y|
          ≤ |w₁| * |pderivU (Function.uncurry X_inv) y| + |w₂| * |pderivS (Function.uncurry X_inv) y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖(w₁, w₂)‖ * 2 + ‖(w₁, w₂)‖ * (2 * C_s) :=
            add_le_add (mul_le_mul hw1 hXu1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hw2 hjb.2.2.1 (abs_nonneg _) (norm_nonneg _))
        _ = (2 + 2 * C_s) * ‖(w₁, w₂)‖ := by ring
    · calc |w₁ * pderivU (Function.uncurry S_inv) y + w₂ * pderivS (Function.uncurry S_inv) y|
          ≤ |w₁| * |pderivU (Function.uncurry S_inv) y| + |w₂| * |pderivS (Function.uncurry S_inv) y| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ‖(w₁, w₂)‖ * (2 * ε) + ‖(w₁, w₂)‖ * 1 :=
            add_le_add (mul_le_mul hw1 hjb.2.1 (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hw2 hSs1 (abs_nonneg _) (norm_nonneg _))
        _ ≤ (2 + 2 * C_s) * ‖(w₁, w₂)‖ := by nlinarith [norm_nonneg (w₁, w₂), hε4, hCs]
  have hM_bd := hM_inv_bd hU_open hV_inv_open hF_cd hF_inv_cd
    (fun y hy => ⟨trivial, hS_inv_Ioo y.1 y.2 hy.2⟩)
    (fun y hy => Prod.ext (hright_inv y.1 y.2 hy.2).1 (hright_inv y.1 y.2 hy.2).2)
    hgf_id
    (fun k hk2 hkK x hx => hF_higher k hk2 hkK x.1 x.2 hx.2) hG1_bd
  have hCK_sub_bd : ∀ k ≤ K, ∀ u, ∀ s ∈ Icc a b,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × ℝ => (X_inv p.1 p.2 - p.1, S_inv p.1 p.2 - p.2)) (u, s)‖ ≤ C'_K := by
    intro k hk u s hs
    have hy : (u, s) ∈ V_inv := ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩
    have hfun : (fun p : ℝ × ℝ => (X_inv p.1 p.2 - p.1, S_inv p.1 p.2 - p.2)) = F_inv - id := by
      funext p; rfl
    rw [hfun]
    have hFi_at : ContDiffAt ℝ ∞ F_inv (u, s) := hF_inv_cd.contDiffAt (hV_inv_open.mem_nhds hy)
    rw [iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := k)
      (hFi_at.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞)) (contDiffAt_id.of_le (by simp : (k : WithTop ℕ∞) ≤ ∞))]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (K + 1), M_inv j :=
      Finset.sum_nonneg fun j _ => by linarith [hM_inv_ge1 j]
    cases k with
    | zero =>
      have h0 : ‖iteratedFDeriv ℝ 0 F_inv (u, s) - iteratedFDeriv ℝ 0 id (u, s)‖ = ‖F_inv (u, s) - (u, s)‖ := by
        have heq : iteratedFDeriv ℝ 0 F_inv (u, s) - iteratedFDeriv ℝ 0 id (u, s) =
            (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm (F_inv (u, s) - (u, s)) := by
          apply ContinuousMultilinearMap.ext; intro v; simp [iteratedFDeriv_zero_apply]
        rw [heq, LinearIsometryEquiv.norm_map]
      rw [h0, Prod.norm_def]
      have hr := hright_inv u s hy.2
      have hS_in : S_inv u s ∈ Icc a b := Ioo_subset_Icc_self (hS_inv_mem u s hy.2)
      have hfz := hF_zero (X_inv u s) (S_inv u s) hS_in
      rw [hr.1, hr.2] at hfz
      rw [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_sub_comm (X_inv u s) u, abs_sub_comm (S_inv u s) s]
      exact (max_le hfz.1 hfz.2).trans (by dsimp only [C'_K]; linarith)
    | succ k' =>
      cases k' with
      | zero =>
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖iteratedFDeriv ℝ 1 F_inv (u, s)‖ ≤ 2 + 2 * C_s := by
          rw [norm_iteratedFDeriv_one]; exact hG1_bd (u, s) hy
        have h2 : ‖iteratedFDeriv ℝ 1 (id : ℝ × ℝ → ℝ × ℝ) (u, s)‖ ≤ 1 := by
          rw [norm_iteratedFDeriv_one, fderiv_id]; exact ContinuousLinearMap.norm_id_le
        dsimp only [C'_K]; linarith
      | succ k'' =>
        have hid0 : iteratedFDeriv ℝ (k'' + 2) (id : ℝ × ℝ → ℝ × ℝ) (u, s) = 0 :=
          iteratedFDeriv_ge_two_clm (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (by omega) (u, s)
        rw [hid0, sub_zero]
        have h1 := hM_bd (k'' + 2) (by omega) hk (u, s) hy
        have hle : M_inv (k'' + 2) ≤ ∑ j ∈ Finset.range (K + 1), M_inv j :=
          Finset.single_le_sum (fun j _ => by linarith [hM_inv_ge1 j])
            (Finset.mem_range.mpr (by omega : k'' + 2 < K + 1))
        dsimp only [C'_K]; linarith
  -- Assemble all conclusions!
  refine ⟨δ', hδ'_pos, X_inv, S_inv,
    contDiff_fst.comp_contDiffOn hF_inv_cd,
    contDiff_snd.comp_contDiffOn hF_inv_cd,
    hinv_per,
    fun u s hs => hS_inv_mem u s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun u s hs => hright_inv u s ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    fun u s hs hS_in => hleft_inv u s hs ⟨by linarith [hS_in.1], by linarith [hS_in.2]⟩,
    fun u s hs => hjac_bounds (u, s) ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩,
    hCK_sub_bd,
    fun p q hpq u s hs => ?_⟩
  have hy : (u, s) ∈ V_inv := ⟨trivial, by linarith [hs.1], by linarith [hs.2]⟩
  have hsub_cd : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ => (X_inv r.1 r.2 - r.1, S_inv r.1 r.2 - r.2)) V_inv :=
    ((contDiff_fst.comp_contDiffOn hF_inv_cd).sub contDiffOn_fst).prodMk
      ((contDiff_snd.comp_contDiffOn hF_inv_cd).sub contDiffOn_snd)
  have hsub_at := hsub_cd.contDiffAt (hV_inv_open.mem_nhds hy)
  refine ⟨?_, ?_⟩
  · exact (abs_iterPDeriv_le_norm_iteratedFDeriv hV_inv_open (contDiff_fst.comp_contDiffOn hsub_cd) p q hy).trans
      ((norm_iteratedFDeriv_fst_le hsub_at (p + q)).trans (hCK_sub_bd (p + q) hpq u s hs))
  · exact (abs_iterPDeriv_le_norm_iteratedFDeriv hV_inv_open (contDiff_snd.comp_contDiffOn hsub_cd) p q hy).trans
      ((norm_iteratedFDeriv_snd_le hsub_at (p + q)).trans (hCK_sub_bd (p + q) hpq u s hs))

end AttractingTori.Proofs.ReturnODE

