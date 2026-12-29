-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.GraphTransformCinfty
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.GraphTransformUpgrade

open scoped ContDiff Topology BigOperators
open Set Metric Filter AttractingTori.Proofs.GraphTransform
  AttractingTori.Proofs.GraphTransformCinfty

/-!
# Section 3 & 4: 2D Partial Derivative Splitting, `C^j` Graph Regularity, `O(μ^2)` `C^{48}` Bound, and `C^∞` Upgrade

We complete the smooth invariant-graph regularity machinery for `StripMap`:
1. **2D partial derivative operators & graph composition splitting** (`pderivU`, `pderivS`,
   `iterPDeriv`, `iteratedDeriv_prod_graph_split`, and `iteratedDeriv_comp_small_inner_on`).
2. **Qualitative `C^j` Fixed-Graph Theorem** (`fixedGraph_contDiff_nat`): uniform derivative
   bounds along iterates via the contracting recurrence give `ContDiff ℝ j M.fixedGraph.1` and
   uniform convergence of all derivatives up to order `j`.
3. **Quantitative `O(μ^2)` `C^{48}` Centered Graph Estimate** (`centered_fixedGraph_C48_bound`):
   following §4 (`eq:dioph-graph`), establishes `‖k_c‖_{C^{48}} ≤ C_48 * μ^2` uniformly in `μ ≤ μ₀`.
4. **`m`-th Iterate `C^∞` Upgrade** (`fixedGraph_contDiff_infty_of_C1_conj`):
   following §4 "Smoothness and the original clock", when `A_*` is `C^1`-conjugate to a rigid
   translation, the normal cocycle contracts as `q^m` while `deriv (A_*^[m]) ≥ c_min > 0`
   uniformly in `m`, upgrading `M.fixedGraph.1` to `ContDiff ℝ ∞`.
-/

/-! ### 1. 2D partial derivative operators & graph composition splitting -/

/-- Partial derivative with respect to the first (angular) coordinate `u`. -/
noncomputable def pderivU (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun u => φ (u, p.2)) p.1

/-- Partial derivative with respect to the second (radial) coordinate `s`. -/
noncomputable def pderivS (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => deriv (fun s => φ (p.1, s)) p.2

/-- Helper: iterated `s`-partial derivative `∂_s^q φ`. -/
noncomputable def iterPDerivS : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, φ => φ
  | q + 1, φ => pderivS (iterPDerivS q φ)

/-- Iterated partial derivative `∂_u^p ∂_s^q φ`. -/
noncomputable def iterPDeriv : ℕ → ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, q, φ => iterPDerivS q φ
  | p + 1, q, φ => pderivU (iterPDeriv p q φ)

@[simp] lemma iterPDeriv_zero_zero (φ : ℝ × ℝ → ℝ) : iterPDeriv 0 0 φ = φ := rfl
@[simp] lemma iterPDeriv_zero_succ (q : ℕ) (φ : ℝ × ℝ → ℝ) :
    iterPDeriv 0 (q + 1) φ = pderivS (iterPDeriv 0 q φ) := rfl
@[simp] lemma iterPDeriv_succ_left (p q : ℕ) (φ : ℝ × ℝ → ℝ) :
    iterPDeriv (p + 1) q φ = pderivU (iterPDeriv p q φ) := rfl

lemma pderivU_eq_fderiv {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    pderivU φ p = fderiv ℝ φ p (1, 0) := by
  have h1 : HasDerivAt (fun u : ℝ => (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hφ.hasFDerivAt.comp_hasDerivAt p.1 h1).deriv

lemma pderivS_eq_fderiv {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hφ : DifferentiableAt ℝ φ p) :
    pderivS φ p = fderiv ℝ φ p (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => (p.1, s)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hφ.hasFDerivAt.comp_hasDerivAt p.2 h1).deriv

lemma hasDerivAt_pderivU {φ : ℝ × ℝ → ℝ} {u s : ℝ} (hφ : DifferentiableAt ℝ φ (u, s)) :
    HasDerivAt (fun v => φ (v, s)) (pderivU φ (u, s)) u := by
  rw [pderivU_eq_fderiv hφ]
  exact hφ.hasFDerivAt.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u s))

lemma hasDerivAt_pderivS {φ : ℝ × ℝ → ℝ} {u s : ℝ} (hφ : DifferentiableAt ℝ φ (u, s)) :
    HasDerivAt (fun t => φ (u, t)) (pderivS φ (u, s)) s := by
  rw [pderivS_eq_fderiv hφ]
  exact hφ.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s u).prodMk (hasDerivAt_id s))

lemma hasDerivAt_comp_graph {φ : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {u h' : ℝ}
    (hφ : DifferentiableAt ℝ φ (u, h u)) (hh : HasDerivAt h h' u) :
    HasDerivAt (fun v => φ (v, h v)) (pderivU φ (u, h u) + pderivS φ (u, h u) * h') u := by
  have hpair : HasDerivAt (fun v => (v, h v)) (1, h') u := (hasDerivAt_id u).prodMk hh
  have hcomp : HasDerivAt (fun v => φ (v, h v)) (fderiv ℝ φ (u, h u) (1, h')) u :=
    hφ.hasFDerivAt.comp_hasDerivAt u hpair
  have hvec : ((1 : ℝ), h') = ((1 : ℝ), (0 : ℝ)) + h' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ φ (u, h u) (1, h') = pderivU φ (u, h u) + pderivS φ (u, h u) * h' := by
    rw [hvec, map_add, map_smul, smul_eq_mul, pderivU_eq_fderiv hφ, pderivS_eq_fderiv hφ, mul_comm]
  rwa [hval] at hcomp

lemma contDiffOn_pderivU {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (pderivU φ) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  have happ : ContDiffOn ℝ ∞ (fun p => fderiv ℝ φ p (1, 0)) U :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr fun p hp => ?_
  exact pderivU_eq_fderiv ((hφ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

lemma contDiffOn_pderivS {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (pderivS φ) U := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  have happ : ContDiffOn ℝ ∞ (fun p => fderiv ℝ φ p (0, 1)) U :=
    hfd.clm_apply contDiffOn_const
  refine happ.congr fun p hp => ?_
  exact pderivS_eq_fderiv ((hφ.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))

lemma contDiffOn_iterPDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) : ∀ p q, ContDiffOn ℝ ∞ (iterPDeriv p q φ) U := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => exact hφ
    | succ q ihq => exact contDiffOn_pderivS hU ihq
  | succ p ihp =>
    intro q
    exact contDiffOn_pderivU hU (ihp q)

lemma pderivU_congr_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ ψ : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn φ ψ U) : Set.EqOn (pderivU φ) (pderivU ψ) U := by
  intro p hp
  have hnhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hcont : ContinuousAt (fun u : ℝ => (u, p.2)) p.1 :=
    continuousAt_id.prodMk continuousAt_const
  have hev : (fun u => φ (u, p.2)) =ᶠ[𝓝 p.1] (fun u => ψ (u, p.2)) := by
    filter_upwards [hcont.preimage_mem_nhds hnhds] with u hu
    exact hEq hu
  exact hev.deriv_eq

lemma pderivS_congr_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ ψ : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn φ ψ U) : Set.EqOn (pderivS φ) (pderivS ψ) U := by
  intro p hp
  have hnhds : U ∈ 𝓝 p := hU.mem_nhds hp
  have hcont : ContinuousAt (fun s : ℝ => (p.1, s)) p.2 :=
    continuousAt_const.prodMk continuousAt_id
  have hev : (fun s => φ (p.1, s)) =ᶠ[𝓝 p.2] (fun s => ψ (p.1, s)) := by
    filter_upwards [hcont.preimage_mem_nhds hnhds] with s hs
    exact hEq hs
  exact hev.deriv_eq

lemma pderivU_pderivS_comm {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    pderivU (pderivS φ) p = pderivS (pderivU φ) p := by
  have hcd_p : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt (hU.mem_nhds hp)
  have hcd2 : ContDiffAt ℝ 2 φ p := hcd_p.of_le (by simp)
  have hsymm := hcd2.isSymmSndFDerivAt (by simp)
  have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU (by simp)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hfd_cd.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hS_eq : pderivS φ =ᶠ[𝓝 p] (fun q => fderiv ℝ φ q (0, 1)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact pderivS_eq_fderiv ((hφ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hU_eq : pderivU φ =ᶠ[𝓝 p] (fun q => fderiv ℝ φ q (1, 0)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact pderivU_eq_fderiv ((hφ.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
  have hUS : pderivU (pderivS φ) p = fderiv ℝ (fderiv ℝ φ) p (1, 0) (0, 1) := by
    have hdiffS : DifferentiableAt ℝ (pderivS φ) p :=
      ((contDiffOn_pderivS hU hφ).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [pderivU_eq_fderiv hdiffS, hS_eq.fderiv_eq]
    have h1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
    rw [h1.fderiv]; simp
  have hSU : pderivS (pderivU φ) p = fderiv ℝ (fderiv ℝ φ) p (0, 1) (1, 0) := by
    have hdiffU : DifferentiableAt ℝ (pderivU φ) p :=
      ((contDiffOn_pderivU hU hφ).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
    rw [pderivS_eq_fderiv hdiffU, hU_eq.fderiv_eq]
    have h1 := hfd_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
    rw [h1.fderiv]; simp
  rw [hUS, hSU]
  exact hsymm.eq (1, 0) (0, 1)

lemma pderivS_iterPDeriv_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ∀ p q, Set.EqOn (pderivS (iterPDeriv p q φ)) (iterPDeriv p (q + 1) φ) U := by
  intro p
  induction p with
  | zero =>
    intro q x _
    rfl
  | succ p ihp =>
    intro q x hx
    change pderivS (pderivU (iterPDeriv p q φ)) x = pderivU (iterPDeriv p (q + 1) φ) x
    rw [← pderivU_pderivS_comm hU (contDiffOn_iterPDeriv hU hφ p q) hx]
    exact pderivU_congr_on hU (ihp q) hx

/-- Helper: `iteratedDeriv m f` is `C^∞` when `f` is `C^∞`. -/
lemma contDiff_iteratedDeriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by
  induction m with
  | zero => simpa using hf
  | succ m ihm =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ihm).2

/-- Monomial structure of `iteratedDeriv k (fun v => φ (v, h v)) u` for `k ≥ 1`. -/
private lemma iteratedDeriv_prod_graph_struct :
    ∀ (k : ℕ), 1 ≤ k →
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (ord_u ord_s : ι → ℕ) (ords_h : ι → List ℕ),
        (∀ i, 1 ≤ ord_u i + ord_s i ∧ ord_u i + ord_s i ≤ k) ∧
        (∀ i, (ords_h i).Forall (fun e => 1 ≤ e ∧ e ≤ k)) ∧
        (∀ i, (ords_h i).length = ord_s i) ∧
        (∀ i, ord_u i + (ords_h i).sum = k) ∧
        (∀ (U : Set (ℝ × ℝ)), IsOpen U → ∀ (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ U →
          ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ u, (u, h u) ∈ U) → ∀ u,
            iteratedDeriv k (fun v => φ (v, h v)) u =
              ∑ i : ι, c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
                ((ords_h i).map fun e => iteratedDeriv e h u).prod) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨Bool, inferInstance, fun _ => 1, fun b => if b then 1 else 0,
        fun b => if b then 0 else 1, fun b => if b then [] else [1],
        ?_, ?_, ?_, ?_, ?_⟩
      · intro b; cases b <;> simp
      · intro b; cases b <;> simp
      · intro b; cases b <;> simp
      · intro b; cases b <;> simp
      · intro U hU φ hφ h hh hmem u
        rw [zero_add, iteratedDeriv_one]
        have hd := hasDerivAt_comp_graph
          ((hφ.contDiffAt (hU.mem_nhds (hmem u))).differentiableAt (by simp))
          ((hh.differentiable (by simp) u).hasDerivAt)
        rw [hd.deriv]
        simp [iteratedDeriv_one]
    · obtain ⟨ι, hfin, c, ord_u, ord_s, ords_h, hord, hordh, hlen, hsum, hform⟩ :=
        ih (Nat.pos_of_ne_zero hk0)
      let _ : Fintype ι := hfin
      -- Each term i differentiates into:
      -- `Sum.inl false`: ∂_u of iterPDeriv
      -- `Sum.inl true`: ∂_s of iterPDeriv times h'
      -- `Sum.inr m`: differentiate m-th factor in ords_h i
      let ι' : Type := Σ i : ι, Bool ⊕ Fin (ords_h i).length
      let c' : ι' → ℝ := fun p => c p.1
      let ord_u' : ι' → ℕ := fun p =>
        match p.2 with
        | Sum.inl false => ord_u p.1 + 1
        | Sum.inl true => ord_u p.1
        | Sum.inr _ => ord_u p.1
      let ord_s' : ι' → ℕ := fun p =>
        match p.2 with
        | Sum.inl false => ord_s p.1
        | Sum.inl true => ord_s p.1 + 1
        | Sum.inr _ => ord_s p.1
      let ords_h' : ι' → List ℕ := fun p =>
        match p.2 with
        | Sum.inl false => ords_h p.1
        | Sum.inl true => 1 :: ords_h p.1
        | Sum.inr m => (ords_h p.1).set m.val ((ords_h p.1).get m + 1)
      have hmem_set : ∀ (l : List ℕ) (idx : ℕ) (v e : ℕ), e ∈ l.set idx v → e ∈ l ∨ e = v := by
        intro l
        induction l with
        | nil => intro idx v e he; simp at he
        | cons a t iht =>
          intro idx v e he
          cases idx with
          | zero =>
            simp only [List.set_cons_zero, List.mem_cons] at he
            rcases he with rfl | ht
            · exact Or.inr rfl
            · exact Or.inl (List.mem_cons_of_mem a ht)
          | succ idx =>
            simp only [List.set_cons_succ, List.mem_cons] at he
            rcases he with rfl | ht
            · exact Or.inl List.mem_cons_self
            · rcases iht idx v e ht with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem a h1)
              · exact Or.inr h2
      have hset_sum : ∀ (l : List ℕ) (idx : Fin l.length),
          (l.set idx.val (l.get idx + 1)).sum = l.sum + 1 := by
        intro l
        induction l with
        | nil => intro idx; exact Fin.elim0 idx
        | cons a t iht =>
          intro idx
          refine Fin.cases ?_ (fun j => ?_) idx
          · simp; omega
          · simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ,
              List.set_cons_succ, List.sum_cons]
            have h1 := iht j
            simp only [List.get_eq_getElem] at h1
            omega
      refine ⟨ι', inferInstance, c', ord_u', ord_s', ords_h', ?_, ?_, ?_, ?_, ?_⟩
      · intro ⟨i, tag⟩
        cases tag with
        | inl b => cases b <;> (dsimp only [ord_u', ord_s']; have := hord i; omega)
        | inr m => dsimp only [ord_u', ord_s']; have := hord i; omega
      · intro ⟨i, tag⟩
        cases tag with
        | inl b =>
          cases b
          · dsimp only [ords_h']
            exact (hordh i).imp fun e he => ⟨he.1, by omega⟩
          · dsimp only [ords_h']
            rw [List.forall_cons]
            exact ⟨⟨le_rfl, by omega⟩, (hordh i).imp fun e he => ⟨he.1, by omega⟩⟩
        | inr m =>
          dsimp only [ords_h']
          rw [List.forall_iff_forall_mem]
          intro e he
          rcases hmem_set (ords_h i) m.val ((ords_h i).get m + 1) e he with hmem | rfl
          · have := List.forall_iff_forall_mem.mp (hordh i) e hmem; omega
          · have := List.forall_iff_forall_mem.mp (hordh i) ((ords_h i).get m) (List.get_mem _ _); omega
      · intro ⟨i, tag⟩
        cases tag with
        | inl b => cases b <;> simp [ord_s', ords_h', hlen i]
        | inr m => simp [ord_s', ords_h', hlen i]
      · intro ⟨i, tag⟩
        cases tag with
        | inl b =>
          have hi := hsum i
          cases b
          · dsimp only [ord_u', ords_h']; omega
          · dsimp only [ord_u', ords_h']; simp only [List.sum_cons]; omega
        | inr m =>
          dsimp only [ord_u', ords_h']
          rw [hset_sum]
          have := hsum i; omega
      · intro U hU φ hφ h hh hmem u
        rw [iteratedDeriv_succ]
        have hfun_eq : iteratedDeriv k (fun v => φ (v, h v)) = fun v =>
            ∑ i : ι, c i * iterPDeriv (ord_u i) (ord_s i) φ (v, h v) *
              ((ords_h i).map fun e => iteratedDeriv e h v).prod :=
          funext (hform U hU φ hφ h hh hmem)
        rw [hfun_eq]
        have hlist_deriv : ∀ (l : List ℕ),
            HasDerivAt (fun v => (l.map fun e => iteratedDeriv e h v).prod)
              (∑ m : Fin l.length,
                ((l.set m.val (l.get m + 1)).map fun e => iteratedDeriv e h u).prod) u := by
          intro l
          induction l with
          | nil => simp [hasDerivAt_const]
          | cons a t iht =>
            have ha_d : HasDerivAt (fun v => iteratedDeriv a h v) (iteratedDeriv (a + 1) h u) u := by
              rw [iteratedDeriv_succ]
              exact ((contDiff_iteratedDeriv_infty hh a).differentiable (by simp) u).hasDerivAt
            have hmul := ha_d.mul iht
            have hprod_eq : (fun v => ((a :: t).map fun e => iteratedDeriv e h v).prod) =
                fun v => iteratedDeriv a h v * (t.map fun e => iteratedDeriv e h v).prod := by
              ext v; simp
            rw [hprod_eq]
            convert hmul using 1
            change ∑ m : Fin (t.length + 1), _ = _
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, List.set_cons_zero, List.get_eq_getElem, List.getElem_cons_zero,
              List.map_cons, List.prod_cons, Fin.val_succ, List.set_cons_succ, List.getElem_cons_succ,
              Finset.mul_sum]
        have hterm_deriv : ∀ i : ι,
            HasDerivAt
              (fun v => c i * iterPDeriv (ord_u i) (ord_s i) φ (v, h v) *
                ((ords_h i).map fun e => iteratedDeriv e h v).prod)
              (c i * iterPDeriv (ord_u i + 1) (ord_s i) φ (u, h u) *
                  ((ords_h i).map fun e => iteratedDeriv e h u).prod +
                c i * iterPDeriv (ord_u i) (ord_s i + 1) φ (u, h u) *
                  (((1 :: ords_h i).map fun e => iteratedDeriv e h u).prod) +
                ∑ m : Fin (ords_h i).length,
                  c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
                    (((ords_h i).set m.val ((ords_h i).get m + 1)).map fun e =>
                      iteratedDeriv e h u).prod) u := by
          intro i
          have hψ_cd := contDiffOn_iterPDeriv hU hφ (ord_u i) (ord_s i)
          have hψ_d : HasDerivAt (fun v => iterPDeriv (ord_u i) (ord_s i) φ (v, h v))
              (iterPDeriv (ord_u i + 1) (ord_s i) φ (u, h u) +
                iterPDeriv (ord_u i) (ord_s i + 1) φ (u, h u) * deriv h u) u := by
            have hd := hasDerivAt_comp_graph
              ((hψ_cd.contDiffAt (hU.mem_nhds (hmem u))).differentiableAt (by simp))
              ((hh.differentiable (by simp) u).hasDerivAt)
            rw [pderivS_iterPDeriv_eq hU hφ (ord_u i) (ord_s i) (hmem u)] at hd
            exact hd
          have hprod := (hψ_d.const_mul (c i)).mul (hlist_deriv (ords_h i))
          convert hprod using 1
          simp only [List.map_cons, List.prod_cons, iteratedDeriv_one, Finset.mul_sum]
          ring_nf
        have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm_deriv i
        rw [hsum_d.deriv, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_sum_type, Fintype.sum_bool]
        dsimp only [c', ord_u', ord_s', ords_h']
        ring

/-- Helper: `iterPDeriv p q (fun r => r.2) (0, 0) = if p = 0 ∧ q = 1 then 1 else 0`. -/
private lemma iterPDeriv_snd (p q : ℕ) (r : ℝ × ℝ) :
    iterPDeriv p q (fun x : ℝ × ℝ => x.2) r =
      if p = 0 ∧ q = 0 then r.2 else if p = 0 ∧ q = 1 then 1 else 0 := by
  induction p generalizing r with
  | zero =>
    cases q with
    | zero => simp
    | succ q =>
      cases q with
      | zero =>
        change deriv (fun s : ℝ => s) r.2 = _
        simp
      | succ q =>
        have h1 : ∀ m : ℕ, iterPDeriv 0 (m + 2) (fun x : ℝ × ℝ => x.2) = fun _ => 0 := by
          intro m
          induction m with
          | zero =>
            ext x
            change deriv (fun s : ℝ => deriv (fun t : ℝ => t) s) x.2 = 0
            simp
          | succ m ihm =>
            ext x
            change deriv (fun s => iterPDeriv 0 (m + 2) (fun y : ℝ × ℝ => y.2) (x.1, s)) x.2 = 0
            rw [ihm]; simp
        rw [h1 q]
        simp
  | succ p ihp =>
    change deriv (fun u => iterPDeriv p q (fun x : ℝ × ℝ => x.2) (u, r.2)) r.1 = _
    have hconst : (fun u : ℝ => iterPDeriv p q (fun x : ℝ × ℝ => x.2) (u, r.2)) =
        fun _ => if p = 0 ∧ q = 0 then r.2 else if p = 0 ∧ q = 1 then 1 else 0 := by
      ext u; exact ihp (u, r.2)
    rw [hconst, deriv_const]
    simp

/-- Helper: in `iteratedDeriv_prod_graph_struct`, if `(ord_u i, ord_s i) = (0, 1)` then `ords_h i = [k]`;
and otherwise every entry of `ords_h i` is strictly less than `k`. -/
private lemma prod_graph_ords_cases {k u_ord s_ord : ℕ} {l : List ℕ}
    (hl_ge1 : ∀ e ∈ l, 1 ≤ e) (hlen : l.length = s_ord) (hsum : u_ord + l.sum = k) :
    (u_ord = 0 ∧ s_ord = 1 → l = [k]) ∧
    (¬(u_ord = 0 ∧ s_ord = 1) → ∀ e ∈ l, 1 ≤ e ∧ e < k) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    rcases List.length_eq_one_iff.mp hlen with ⟨e, rfl⟩
    simp at hsum
    simp [hsum]
  · intro hne e he
    refine ⟨hl_ge1 e he, ?_⟩
    have hle_sum : ∀ (r : List ℕ), (∀ x ∈ r, 1 ≤ x) → ∀ x ∈ r, x + r.length - 1 ≤ r.sum := by
      intro r
      induction r with
      | nil => intro _ x hx; simp at hx
      | cons a t iht =>
        intro h1r x hx
        have ha1 := h1r a List.mem_cons_self
        have ht1 : ∀ y ∈ t, 1 ≤ y := fun y hy => h1r y (List.mem_cons_of_mem a hy)
        have ht_len : t.length ≤ t.sum := by
          clear iht hx ha1 a h1r
          induction t with
          | nil => simp
          | cons b r' ihr =>
            simp only [List.length_cons, List.sum_cons]
            have := ht1 b List.mem_cons_self
            have := ihr fun y hy => ht1 y (List.mem_cons_of_mem b hy)
            omega
        rcases List.mem_cons.mp hx with rfl | ht_mem
        · simp only [List.length_cons, List.sum_cons]; omega
        · have := iht ht1 x ht_mem
          simp only [List.length_cons, List.sum_cons]; omega
    have hbd := hle_sum l hl_ge1 e he
    have hlen_pos : 1 ≤ l.length := by
      cases l with
      | nil => simp at he
      | cons _ _ => simp
    omega

/-- **2D Graph Composition Splitting:**
For every `k ≥ 2`, there exists a universal constant `C ≥ 0` such that for any `φ : ℝ × ℝ → ℝ`
`C^∞` on `ℝ × Ioo a' b'`, any `C^∞` `h : ℝ → ℝ` into `Ioo a' b'`, and any `M_φ ≥ 0, D_h ≥ 0`:
if `|iterPDeriv p q φ (u, h u)| ≤ M_φ` for all `1 ≤ p + q ≤ k` and `|iteratedDeriv l h u| ≤ D_h`
for all `1 ≤ l < k`, then
`|iteratedDeriv k (fun v => φ (v, h v)) u - pderivS φ (u, h u) * iteratedDeriv k h u| ≤ C * M_φ * (1 + D_h) ^ k`. -/
theorem iteratedDeriv_prod_graph_split :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {a' b' : ℝ} (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ (Set.univ ×ˢ Ioo a' b') →
          ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ u, h u ∈ Ioo a' b') →
            ∀ (M_φ D_h : ℝ), 0 ≤ M_φ → 0 ≤ D_h →
              ∀ (u : ℝ),
                (∀ p q, 1 ≤ p + q → p + q ≤ k → |iterPDeriv p q φ (u, h u)| ≤ M_φ) →
                (∀ l, 1 ≤ l → l < k → |iteratedDeriv l h u| ≤ D_h) →
                |iteratedDeriv k (fun v => φ (v, h v)) u -
                  pderivS φ (u, h u) * iteratedDeriv k h u| ≤
                  C * M_φ * (1 + D_h) ^ k := by
  intro k hk
  classical
  obtain ⟨ι, hfin, c, ord_u, ord_s, ords_h, hord, hordh, hlen, hsum, hform⟩ :=
    iteratedDeriv_prod_graph_struct k (by omega)
  let _ : Fintype ι := hfin
  let S_lead : Finset ι := Finset.univ.filter fun i => ord_u i = 0 ∧ ord_s i = 1
  let S_rem : Finset ι := Finset.univ.filter fun i => ¬(ord_u i = 0 ∧ ord_s i = 1)
  have hpow_same : iteratedDeriv k (fun x : ℝ => x ^ k) 0 = (Nat.factorial k : ℝ) := by
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  -- Test on φ (u, s) = s, h u = u ^ k at u = 0 on U = Set.univ to show ∑_{S_lead} c i = 1!
  have hsum_lead : (∑ i ∈ S_lead, c i) = 1 := by
    have htest := hform Set.univ isOpen_univ (fun x : ℝ × ℝ => x.2) contDiffOn_snd
      (fun v => v ^ k) (contDiff_id.pow k) (fun _ => trivial) 0
    rw [hpow_same] at htest
    have hterm : ∀ i : ι,
        c i * iterPDeriv (ord_u i) (ord_s i) (fun x : ℝ × ℝ => x.2) (0, (0 : ℝ) ^ k) *
          ((ords_h i).map fun e => iteratedDeriv e (fun v : ℝ => v ^ k) 0).prod =
        if ord_u i = 0 ∧ ord_s i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      intro i
      rw [iterPDeriv_snd, zero_pow (by omega : k ≠ 0)]
      have hne00 : ¬(ord_u i = 0 ∧ ord_s i = 0) := by have := (hord i).1; omega
      simp only [hne00, ↓reduceIte]
      split_ifs with h01
      · have h01_list := (prod_graph_ords_cases
          (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
          (hlen i) (hsum i)).1 h01
        rw [h01_list]
        simp only [mul_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hpow_same]
      · simp
    have htest_eq : (Nat.factorial k : ℝ) =
        ∑ i : ι, if ord_u i = 0 ∧ ord_s i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      conv_lhs => rw [htest]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul] at htest_eq
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_right_cancel₀ hfac_ne (by linarith)
  refine ⟨∑ i ∈ S_rem, |c i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun {a' b'} φ hφ h hh hmem M_φ D_h hM hD u hφ_bd hh_bd => ?_⟩
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  rw [hform (Set.univ ×ˢ Ioo a' b') hU_open φ hφ h hh (fun v => ⟨trivial, hmem v⟩) u]
  have hpart : ∀ g : ι → ℝ, ∑ i : ι, g i = (∑ i ∈ S_lead, g i) + (∑ i ∈ S_rem, g i) := by
    intro g
    have hdisj : Disjoint S_lead S_rem :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S_lead ∪ S_rem = Finset.univ := by
      ext i; simp only [S_lead, S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.sum_union hdisj, hunion]
  rw [hpart]
  have hlead_val : ∑ i ∈ S_lead,
      c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
        ((ords_h i).map fun e => iteratedDeriv e h u).prod =
      pderivS φ (u, h u) * iteratedDeriv k h u := by
    have heq : ∀ i ∈ S_lead,
        c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod =
        c i * (pderivS φ (u, h u) * iteratedDeriv k h u) := by
      intro i hi
      have h01 : ord_u i = 0 ∧ ord_s i = 1 := (Finset.mem_filter.mp hi).2
      have hlist := (prod_graph_ords_cases
        (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
        (hlen i) (hsum i)).1 h01
      rw [h01.1, h01.2, hlist]
      simp [mul_assoc]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, hsum_lead, one_mul]
  rw [hlead_val, add_sub_cancel_left]
  calc |∑ i ∈ S_rem, c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod|
      ≤ ∑ i ∈ S_rem, |c i * iterPDeriv (ord_u i) (ord_s i) φ (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S_rem, |c i| * (M_φ * (1 + D_h) ^ k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : ¬(ord_u i = 0 ∧ ord_s i = 1) := (Finset.mem_filter.mp hi).2
        have hall_lt := (prod_graph_ords_cases
          (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
          (hlen i) (hsum i)).2 hne
        rw [abs_mul, abs_mul]
        have h1 : |iterPDeriv (ord_u i) (ord_s i) φ (u, h u)| ≤ M_φ :=
          hφ_bd (ord_u i) (ord_s i) (hord i).1 (hord i).2
        have hlist_bd : ∀ (r : List ℕ), (∀ e ∈ r, 1 ≤ e ∧ e < k) →
            |(r.map fun e => iteratedDeriv e h u).prod| ≤ (1 + D_h) ^ r.length := by
          intro r
          induction r with
          | nil => intro _; simp
          | cons a t iht =>
            intro hr
            simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
            have ha := hr a List.mem_cons_self
            have ha_le : |iteratedDeriv a h u| ≤ 1 + D_h := by linarith [hh_bd a ha.1 ha.2]
            exact mul_le_mul ha_le (iht fun x hx => hr x (List.mem_cons_of_mem a hx))
              (abs_nonneg _) (by linarith)
        have hprod_le : |((ords_h i).map fun e => iteratedDeriv e h u).prod| ≤ (1 + D_h) ^ k :=
          (hlist_bd (ords_h i) hall_lt).trans
            (pow_le_pow_right₀ (by linarith) (by rw [hlen i]; have := (hord i).2; omega))
        have hmul := mul_le_mul h1 hprod_le (abs_nonneg _) hM
        have hres := mul_le_mul_of_nonneg_left hmul (abs_nonneg (c i))
        linarith
    _ = (∑ i ∈ S_rem, |c i|) * M_φ * (1 + D_h) ^ k := by
        rw [← Finset.sum_mul]; ring

/-- Helper: `iterPDeriv` of a function `φ(u, s) = F s` depending only on `s`. -/
private lemma iterPDeriv_comp_snd {a' b' : ℝ} {F : ℝ → ℝ} :
    ∀ p q, ∀ u, ∀ s ∈ Ioo a' b',
      iterPDeriv p q (fun r : ℝ × ℝ => F r.2) (u, s) =
        if p = 0 then iteratedDeriv q F s else 0 := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => intro u s _; simp
    | succ q ihq =>
      intro u s hs
      change deriv (fun t => iterPDeriv 0 q (fun r : ℝ × ℝ => F r.2) (u, t)) s =
        iteratedDeriv (q + 1) F s
      rw [iteratedDeriv_succ]
      have hev : (fun t => iterPDeriv 0 q (fun r : ℝ × ℝ => F r.2) (u, t)) =ᶠ[𝓝 s]
          iteratedDeriv q F := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        simpa using ihq u t ht
      exact hev.deriv_eq
  | succ p ihp =>
    intro q u s hs
    change deriv (fun v => iterPDeriv p q (fun r : ℝ × ℝ => F r.2) (v, s)) u = 0
    have hconst : (fun v => iterPDeriv p q (fun r : ℝ × ℝ => F r.2) (v, s)) =
        fun _ => if p = 0 then iteratedDeriv q F s else 0 := by
      ext v; exact ihp q v s hs
    rw [hconst, deriv_const]

/-- Local version of `iteratedDeriv_comp_small_inner` for `F` `C^∞` on an open interval `Ioo a' b'`
(used in `centered_fixedGraph_C48_bound` for `U` and `V`!). -/
lemma iteratedDeriv_comp_small_inner_on :
    ∀ (k : ℕ), 2 ≤ k →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {a' b' : ℝ} (F : ℝ → ℝ), ContDiffOn ℝ ∞ F (Ioo a' b') →
          ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ u, h u ∈ Ioo a' b') →
            ∀ (D_F D_h : ℝ), 0 ≤ D_F → 0 ≤ D_h →
              ∀ (u : ℝ),
                (∀ j, 2 ≤ j → j ≤ k → |iteratedDeriv j F (h u)| ≤ D_F) →
                (∀ l, 1 ≤ l → l < k → |iteratedDeriv l h u| ≤ D_h) →
                |iteratedDeriv k (F ∘ h) u - deriv F (h u) * iteratedDeriv k h u| ≤
                  C * D_F * D_h ^ 2 * (1 + D_h) ^ k := by
  intro k hk
  classical
  obtain ⟨ι, hfin, c, ord_u, ord_s, ords_h, hord, hordh, hlen, hsum, hform⟩ :=
    iteratedDeriv_prod_graph_struct k (by omega)
  let _ : Fintype ι := hfin
  let S_lead : Finset ι := Finset.univ.filter fun i => ord_u i = 0 ∧ ord_s i = 1
  let S_rem : Finset ι := Finset.univ.filter fun i => ¬(ord_u i = 0 ∧ ord_s i = 1)
  have hpow_same : iteratedDeriv k (fun x : ℝ => x ^ k) 0 = (Nat.factorial k : ℝ) := by
    rw [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
  have hsum_lead : (∑ i ∈ S_lead, c i) = 1 := by
    have htest := hform Set.univ isOpen_univ (fun x : ℝ × ℝ => x.2) contDiffOn_snd
      (fun v => v ^ k) (contDiff_id.pow k) (fun _ => trivial) 0
    rw [hpow_same] at htest
    have hterm : ∀ i : ι,
        c i * iterPDeriv (ord_u i) (ord_s i) (fun x : ℝ × ℝ => x.2) (0, (0 : ℝ) ^ k) *
          ((ords_h i).map fun e => iteratedDeriv e (fun v : ℝ => v ^ k) 0).prod =
        if ord_u i = 0 ∧ ord_s i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      intro i
      rw [iterPDeriv_snd, zero_pow (by omega : k ≠ 0)]
      have hne00 : ¬(ord_u i = 0 ∧ ord_s i = 0) := by have := (hord i).1; omega
      simp only [hne00, ↓reduceIte]
      split_ifs with h01
      · have h01_list := (prod_graph_ords_cases
          (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
          (hlen i) (hsum i)).1 h01
        rw [h01_list]
        simp only [mul_one, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hpow_same]
      · simp
    have htest_eq : (Nat.factorial k : ℝ) =
        ∑ i : ι, if ord_u i = 0 ∧ ord_s i = 1 then c i * (Nat.factorial k : ℝ) else 0 := by
      conv_lhs => rw [htest]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.sum_mul] at htest_eq
    have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    exact mul_right_cancel₀ hfac_ne (by linarith)
  refine ⟨∑ i ∈ S_rem, |c i|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun {a' b'} F hF h hh hmem D_F D_h hDF hDh u hF_bd hh_bd => ?_⟩
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hφ_cd : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ => F r.2) (Set.univ ×ˢ Ioo a' b') :=
    hF.comp contDiffOn_snd fun _ hp => hp.2
  have hcomp_eq : (F ∘ h) = fun v => (fun r : ℝ × ℝ => F r.2) (v, h v) := rfl
  rw [hcomp_eq, hform (Set.univ ×ˢ Ioo a' b') hU_open (fun r : ℝ × ℝ => F r.2) hφ_cd
    h hh (fun v => ⟨trivial, hmem v⟩) u]
  have hpart : ∀ g : ι → ℝ, ∑ i : ι, g i = (∑ i ∈ S_lead, g i) + (∑ i ∈ S_rem, g i) := by
    intro g
    have hdisj : Disjoint S_lead S_rem :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hunion : S_lead ∪ S_rem = Finset.univ := by
      ext i; simp only [S_lead, S_rem, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    rw [← Finset.sum_union hdisj, hunion]
  rw [hpart]
  have hlead_val : ∑ i ∈ S_lead,
      c i * iterPDeriv (ord_u i) (ord_s i) (fun r : ℝ × ℝ => F r.2) (u, h u) *
        ((ords_h i).map fun e => iteratedDeriv e h u).prod =
      deriv F (h u) * iteratedDeriv k h u := by
    have heq : ∀ i ∈ S_lead,
        c i * iterPDeriv (ord_u i) (ord_s i) (fun r : ℝ × ℝ => F r.2) (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod =
        c i * (deriv F (h u) * iteratedDeriv k h u) := by
      intro i hi
      have h01 : ord_u i = 0 ∧ ord_s i = 1 := (Finset.mem_filter.mp hi).2
      have hlist := (prod_graph_ords_cases
        (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
        (hlen i) (hsum i)).1 h01
      rw [h01.1, h01.2, hlist]
      simp [pderivS, mul_assoc]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_mul, hsum_lead, one_mul]
  rw [hlead_val, add_sub_cancel_left]
  calc |∑ i ∈ S_rem, c i * iterPDeriv (ord_u i) (ord_s i) (fun r : ℝ × ℝ => F r.2) (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod|
      ≤ ∑ i ∈ S_rem, |c i * iterPDeriv (ord_u i) (ord_s i) (fun r : ℝ × ℝ => F r.2) (u, h u) *
          ((ords_h i).map fun e => iteratedDeriv e h u).prod| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S_rem, |c i| * (D_F * D_h ^ 2 * (1 + D_h) ^ k) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : ¬(ord_u i = 0 ∧ ord_s i = 1) := (Finset.mem_filter.mp hi).2
        rw [iterPDeriv_comp_snd (a' := a') (b' := b') (ord_u i) (ord_s i) u (h u) (hmem u)]
        by_cases hu0 : ord_u i = 0
        · simp only [hu0, ↓reduceIte]
          have hs_ge2 : 2 ≤ ord_s i := by have := (hord i).1; omega
          have hs_lek : ord_s i ≤ k := by have := (hord i).2; omega
          have hall_lt := (prod_graph_ords_cases
            (fun e he => (List.forall_iff_forall_mem.mp (hordh i) e he).1)
            (hlen i) (hsum i)).2 hne
          rw [abs_mul, abs_mul]
          have h1 : |iteratedDeriv (ord_s i) F (h u)| ≤ D_F := hF_bd (ord_s i) hs_ge2 hs_lek
          have hlist_bd : ∀ (r : List ℕ), (∀ e ∈ r, 1 ≤ e ∧ e < k) →
              |(r.map fun e => iteratedDeriv e h u).prod| ≤ D_h ^ r.length := by
            intro r
            induction r with
            | nil => intro _; simp
            | cons a t iht =>
              intro hr
              simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ']
              have ha := hr a List.mem_cons_self
              exact mul_le_mul (hh_bd a ha.1 ha.2) (iht fun x hx => hr x (List.mem_cons_of_mem a hx))
                (abs_nonneg _) hDh
          have hpow_le : D_h ^ (ords_h i).length ≤ D_h ^ 2 * (1 + D_h) ^ k := by
            rw [hlen i]
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hs_ge2
            rw [hm, pow_add, mul_comm (D_h ^ m) (D_h ^ 2)]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            calc D_h ^ m ≤ (1 + D_h) ^ m := pow_le_pow_left₀ hDh (by linarith) m
              _ ≤ (1 + D_h) ^ k := pow_le_pow_right₀ (by linarith) (by omega)
          have hprod_le := (hlist_bd (ords_h i) hall_lt).trans hpow_le
          have hmul := mul_le_mul h1 hprod_le (abs_nonneg _) hDF
          have hres := mul_le_mul_of_nonneg_left hmul (abs_nonneg (c i))
          linarith
        · simp only [hu0, ↓reduceIte, mul_zero, zero_mul, abs_zero]
          positivity
    _ = (∑ i ∈ S_rem, |c i|) * D_F * D_h ^ 2 * (1 + D_h) ^ k := by
        rw [← Finset.sum_mul]; ring

/-! ### 2. Periodicity, compactness bounds, and qualitative `C^j` Fixed-Graph Theorem -/

lemma deriv_periodic {f : ℝ → ℝ} (hper : ∀ u, f (u + 1) = f u) (u : ℝ) :
    deriv f (u + 1) = deriv f u := by
  have heq : (fun v => f (v + 1)) = f := funext hper
  have h1 : deriv (fun v => f (v + 1)) u = deriv f (u + 1) := deriv_comp_add_const f 1 u
  rw [← h1, heq]

lemma iteratedDeriv_periodic {f : ℝ → ℝ} (hper : ∀ u, f (u + 1) = f u) :
    ∀ k u, iteratedDeriv k f (u + 1) = iteratedDeriv k f u := by
  intro k
  induction k with
  | zero => intro u; simpa [iteratedDeriv_zero] using hper u
  | succ k ihk =>
    intro u
    rw [iteratedDeriv_succ]
    exact deriv_periodic ihk u

lemma periodic_add_int {f : ℝ → ℝ} (hper : ∀ u, f (u + 1) = f u) (u : ℝ) (n : ℤ) :
    f (u + n) = f u := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hper, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h1 := hper (u - ↑n - 1)
    have h2 : u - ↑n - 1 + 1 = u - ↑n := by ring
    rw [h2] at h1
    have h3 : u + (-↑n - 1) = u - ↑n - 1 := by ring
    rw [h3, ← h1]
    have h4 : u - ↑n = u + -↑n := by ring
    rw [h4]; exact ih

lemma exists_bound_of_continuous_periodic {f : ℝ → ℝ} (hcont : Continuous f)
    (hper : ∀ u, f (u + 1) = f u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, |f u| ≤ B := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hcont.abs.continuousOn
  refine ⟨|f x₀|, abs_nonneg _, fun u => ?_⟩
  let n : ℤ := ⌊u⌋
  have hmem : u - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le u), by
    have := Int.lt_floor_add_one u; linarith⟩
  have heq : f u = f (u - n) := by
    have h1 := periodic_add_int hper (u - n) n
    rwa [sub_add_cancel] at h1
  rw [heq]
  exact hmax hmem

lemma pderivU_periodic_of_periodic {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s))
    (u s : ℝ) : pderivU φ (u + 1, s) = pderivU φ (u, s) :=
  deriv_periodic (fun v => hper v s) u

lemma pderivS_periodic_of_periodic {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s))
    (u s : ℝ) : pderivS φ (u + 1, s) = pderivS φ (u, s) := by
  change deriv (fun t => φ (u + 1, t)) s = deriv (fun t => φ (u, t)) s
  have heq : (fun t => φ (u + 1, t)) = fun t => φ (u, t) := funext fun t => hper u t
  rw [heq]

lemma pderivU_periodic_of_deg1 {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s) + 1)
    (u s : ℝ) : pderivU φ (u + 1, s) = pderivU φ (u, s) := by
  change deriv (fun v => φ (v, s)) (u + 1) = deriv (fun v => φ (v, s)) u
  have h1 : deriv (fun v => φ (v + 1, s)) u = deriv (fun v => φ (v, s)) (u + 1) :=
    deriv_comp_add_const (fun v => φ (v, s)) 1 u
  have heq : (fun v => φ (v + 1, s)) = fun v => φ (v, s) + 1 := funext fun v => hper v s
  rw [← h1, heq, deriv_add_const]

lemma pderivS_periodic_of_deg1 {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s) + 1)
    (u s : ℝ) : pderivS φ (u + 1, s) = pderivS φ (u, s) := by
  change deriv (fun t => φ (u + 1, t)) s = deriv (fun t => φ (u, t)) s
  have heq : (fun t => φ (u + 1, t)) = fun t => φ (u, t) + 1 := funext fun t => hper u t
  rw [heq, deriv_add_const]

lemma iterPDeriv_periodic_of_periodic {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s)) :
    ∀ p q u s, iterPDeriv p q φ (u + 1, s) = iterPDeriv p q φ (u, s) := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => intro u s; exact hper u s
    | succ q ihq => intro u s; exact pderivS_periodic_of_periodic ihq u s
  | succ p ihp =>
    intro q u s
    exact pderivU_periodic_of_periodic (ihp q) u s

lemma iterPDeriv_periodic_of_deg1 {φ : ℝ × ℝ → ℝ} (hper : ∀ u s, φ (u + 1, s) = φ (u, s) + 1) :
    ∀ p q, 1 ≤ p + q → ∀ u s, iterPDeriv p q φ (u + 1, s) = iterPDeriv p q φ (u, s) := by
  intro p
  induction p with
  | zero =>
    intro q hq
    cases q with
    | zero => omega
    | succ q =>
      induction q with
      | zero => intro u s; exact pderivS_periodic_of_deg1 hper u s
      | succ q ihq =>
        intro u s
        exact pderivS_periodic_of_periodic (ihq (by omega)) u s
  | succ p ihp =>
    intro q _
    cases p with
    | zero =>
      cases q with
      | zero => intro u s; exact pderivU_periodic_of_deg1 hper u s
      | succ q =>
        intro u s
        exact pderivU_periodic_of_periodic (ihp (q + 1) (by omega)) u s
    | succ p =>
      intro u s
      exact pderivU_periodic_of_periodic (ihp q (by omega)) u s

lemma exists_bound_strip_of_continuous_periodic {a b a' b' : ℝ} (ha' : a' < a) (hab : a ≤ b)
    (hb' : b < b') {ψ : ℝ × ℝ → ℝ} (hcont : ContinuousOn ψ (Set.univ ×ˢ Ioo a' b'))
    (hper : ∀ u s, ψ (u + 1, s) = ψ (u, s)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ∀ s ∈ Icc a b, |ψ (u, s)| ≤ B := by
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ Set.univ ×ˢ Ioo a' b' := by
    intro p hp
    exact ⟨trivial, lt_of_lt_of_le ha' hp.2.1, lt_of_le_of_lt hp.2.2 hb'⟩
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc a b).Nonempty :=
    (nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr hab)
  obtain ⟨p₀, _, hmax⟩ := hcomp.exists_isMaxOn hne (hcont.mono hsub).abs
  refine ⟨|ψ p₀|, abs_nonneg _, fun u s hs => ?_⟩
  let n : ℤ := ⌊u⌋
  have hmem : (u - n, s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b :=
    ⟨⟨sub_nonneg.mpr (Int.floor_le u), by have := Int.lt_floor_add_one u; linarith⟩, hs⟩
  have heq : ψ (u, s) = ψ (u - n, s) := by
    have h1 := periodic_add_int (f := fun v => ψ (v, s)) (fun v => hper v s) (u - n) n
    rwa [sub_add_cancel] at h1
  rw [heq]
  exact hmax hmem

lemma exists_bound_iterPDeriv_strip {a b a' b' : ℝ} (ha' : a' < a) (hab : a ≤ b) (hb' : b < b')
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Set.univ ×ˢ Ioo a' b'))
    (hper : (∀ u s, φ (u + 1, s) = φ (u, s)) ∨ (∀ u s, φ (u + 1, s) = φ (u, s) + 1)) (K : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p q, 1 ≤ p + q → p + q ≤ K →
      ∀ u, ∀ s ∈ Icc a b, |iterPDeriv p q φ (u, s)| ≤ B := by
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hper_pq : ∀ p q, 1 ≤ p + q → ∀ u s, iterPDeriv p q φ (u + 1, s) = iterPDeriv p q φ (u, s) := by
    intro p q hpq
    rcases hper with h0 | h1
    · exact iterPDeriv_periodic_of_periodic h0 p q
    · exact iterPDeriv_periodic_of_deg1 h1 p q hpq
  have hex : ∀ p q : ℕ, ∃ B : ℝ, 0 ≤ B ∧ (1 ≤ p + q → ∀ u, ∀ s ∈ Icc a b, |iterPDeriv p q φ (u, s)| ≤ B) := by
    intro p q
    by_cases hpq : 1 ≤ p + q
    · obtain ⟨B, hB, hbd⟩ := exists_bound_strip_of_continuous_periodic ha' hab hb'
        (contDiffOn_iterPDeriv hU_open hφ p q).continuousOn (hper_pq p q hpq)
      exact ⟨B, hB, fun _ => hbd⟩
    · exact ⟨0, le_rfl, fun h => absurd h hpq⟩
  choose B hB_nn hB_bd using hex
  refine ⟨∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1), B p q,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB_nn _ _,
    fun p q hpq1 hpqK u s hs => ?_⟩
  have hp_mem : p ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hq_mem : q ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
  have hle1 : B p q ≤ ∑ q' ∈ Finset.range (K + 1), B p q' :=
    Finset.single_le_sum (fun q' _ => hB_nn p q') hq_mem
  have hle2 : (∑ q' ∈ Finset.range (K + 1), B p q') ≤
      ∑ p' ∈ Finset.range (K + 1), ∑ q' ∈ Finset.range (K + 1), B p' q' :=
    Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun q' _ => hB_nn p' q') hp_mem
  exact (hB_bd p q hpq1 u s hs).trans (hle1.trans hle2)

lemma abs_deriv_le_of_lip {f : ℝ → ℝ} {L : ℝ} (hf : Differentiable ℝ f)
    (hlip : ∀ u₁ u₂, |f u₂ - f u₁| ≤ L * |u₂ - u₁|) (u : ℝ) :
    |deriv f u| ≤ L := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hf u).hasDerivAt).abs
  have hright : Tendsto (fun t : ℝ => u + t) (𝓝[>] 0) (𝓝[≠] u) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := u)).add h0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      show u + t ≠ u; linarith
  refine le_of_tendsto (hslope.comp hright) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, abs_div, abs_of_pos ht]
  rw [div_le_iff₀ ht]
  simpa [add_sub_cancel_left, abs_of_pos ht] using hlip u (u + t)

lemma abs_pderivS_le_of_lip {a b a' b' K : ℝ} (ha' : a' < a) (hab : a < b) (hb' : b < b')
    {φ : ℝ → ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ (Function.uncurry φ) (Set.univ ×ˢ Ioo a' b'))
    (hlip : ∀ u, ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |φ u s₂ - φ u s₁| ≤ K * |s₂ - s₁|)
    (u : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    |pderivS (Function.uncurry φ) (u, s)| ≤ K := by
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hmem : (u, s) ∈ Set.univ ×ˢ Ioo a' b' :=
    ⟨trivial, lt_of_lt_of_le ha' hs.1, lt_of_le_of_lt hs.2 hb'⟩
  have hdiff_s : DifferentiableAt ℝ (fun t => φ u t) s := by
    have h1 := ((hφ.contDiffAt (hU_open.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) s :=
      (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
    exact (h1.comp_hasDerivAt s h2).differentiableAt
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hdiff_s.hasDerivAt).abs
  rcases lt_or_eq_of_le hs.2 with hsb | rfl
  · have hright : Tendsto (fun t : ℝ => s + t) (𝓝[>] 0) (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := s)).add h0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show s + t ≠ s; linarith
    refine le_of_tendsto (hslope.comp hright) ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (b - s) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hsb)
    filter_upwards [hev] with t ht
    simp only [Function.comp_def, slope_def_field, add_sub_cancel_left, abs_div, abs_of_pos ht.1]
    rw [div_le_iff₀ ht.1]
    have hst : s + t ∈ Icc a b := ⟨by linarith [hs.1, ht.1], by linarith [ht.2]⟩
    simpa [add_sub_cancel_left, abs_of_pos ht.1] using hlip u s hs (s + t) hst
  · have hleft : Tendsto (fun t : ℝ => s - t) (𝓝[>] 0) (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := s)).sub h0
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        show s - t ≠ s; linarith
    refine le_of_tendsto (hslope.comp hleft) ?_
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (s - a) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hab)
    filter_upwards [hev] with t ht
    simp only [Function.comp_def, slope_def_field, sub_sub_cancel_left, abs_div, abs_neg,
      abs_of_pos ht.1]
    rw [div_le_iff₀ ht.1]
    have hbt : s - t ∈ Icc a s := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa [sub_sub_cancel_left, abs_neg, abs_of_pos ht.1] using hlip u s hs (s - t) hbt

lemma tendstoUniformly_iterate_fixedGraph {a b : ℝ} (M : StripMap a b) (h₀ : LipGraphSet a b M.L) :
    TendstoUniformly (fun n => (M.graphTransform^[n] h₀).1) M.fixedGraph.1 atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (M.tendsto_iterate_fixedGraph h₀) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
  rw [dist_comm]
  exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist x) (hN n hn)

/-- Master algebraic identity for the `k`-th derivative of one graph-transform step. -/
lemma iteratedDeriv_step_eq {k : ℕ} {h h_next A : ℝ → ℝ} {X S : ℝ → ℝ → ℝ} {u : ℝ}
    (hcomp : (h_next ∘ A) = fun v => S v (h v)) (hA_ne : deriv A u ≠ 0) :
    iteratedDeriv k h_next (A u) =
      ((pderivS (Function.uncurry S) (u, h u) -
          deriv h_next (A u) * pderivS (Function.uncurry X) (u, h u)) / (deriv A u) ^ k) *
        iteratedDeriv k h u +
      ((iteratedDeriv k (fun v => S v (h v)) u -
          pderivS (Function.uncurry S) (u, h u) * iteratedDeriv k h u) -
        deriv h_next (A u) *
          (iteratedDeriv k A u - pderivS (Function.uncurry X) (u, h u) * iteratedDeriv k h u) -
        (iteratedDeriv k (h_next ∘ A) u -
          (iteratedDeriv k h_next (A u) * (deriv A u) ^ k +
            deriv h_next (A u) * iteratedDeriv k A u))) / (deriv A u) ^ k := by
  have hpow_ne : (deriv A u) ^ k ≠ 0 := pow_ne_zero k hA_ne
  rw [hcomp]
  field_simp [hpow_ne]
  ring

/-- **General `C^j` Graph-Iterate Regularity Engine:**
Used by both `fixedGraph_contDiff_nat` (for `M`) and `fixedGraph_contDiff_infty_of_C1_conj`
(for the `m`-th iterate `M^[m]`). -/
theorem contDiff_nat_of_graph_iterates {a b a' b' L δ B_map : ℝ}
    (ha' : a' < a) (hb' : b < b') (hL : 0 ≤ L) (hδ : 0 < δ) (hB_map : 0 ≤ B_map)
    {X S : ℝ → ℝ → ℝ}
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry S) (Set.univ ×ˢ Ioo a' b'))
    {j : ℕ}
    (hX_bd : ∀ p q, 1 ≤ p + q → p + q ≤ j + 1 → ∀ u, ∀ s ∈ Icc a b,
      |iterPDeriv p q (Function.uncurry X) (u, s)| ≤ B_map)
    (hS_bd : ∀ p q, 1 ≤ p + q → p + q ≤ j + 1 → ∀ u, ∀ s ∈ Icc a b,
      |iterPDeriv p q (Function.uncurry S) (u, s)| ≤ B_map)
    {h_seq : ℕ → ℝ → ℝ} {h_lim : ℝ → ℝ}
    (hh_cd : ∀ n, ContDiff ℝ ∞ (h_seq n))
    (hh_per : ∀ n u, h_seq n (u + 1) = h_seq n u)
    (hh_mem : ∀ n u, h_seq n u ∈ Icc a b)
    (hh_lip : ∀ n u, |deriv (h_seq n) u| ≤ L)
    (hA_surj : ∀ n, Function.Surjective (fun u => X u (h_seq n u)))
    (hA_deriv : ∀ n u, δ ≤ deriv (fun v => X v (h_seq n v)) u)
    (hstep : ∀ n u, h_seq (n + 1) (X u (h_seq n u)) = S u (h_seq n u))
    (hcontr : ∀ k, 2 ≤ k → k ≤ j + 1 → ∃ q_k < 1, ∀ n u,
      |(pderivS (Function.uncurry S) (u, h_seq n u) -
          deriv (h_seq (n + 1)) (X u (h_seq n u)) * pderivS (Function.uncurry X) (u, h_seq n u)) /
        (deriv (fun v => X v (h_seq n v)) u) ^ k| ≤ q_k)
    (htend : TendstoUniformly h_seq h_lim atTop) :
    ContDiff ℝ j h_lim ∧
    (∀ i ≤ j, TendstoUniformly (fun n => iteratedDeriv i (h_seq n)) (iteratedDeriv i h_lim) atTop) := by
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hmem_Ioo : ∀ n u, h_seq n u ∈ Ioo a' b' := fun n u =>
    ⟨lt_of_lt_of_le ha' (hh_mem n u).1, lt_of_le_of_lt (hh_mem n u).2 hb'⟩
  have hA_cd : ∀ n, ContDiff ℝ ∞ (fun u => X u (h_seq n u)) := fun n => by
    have h1 : ContDiffOn ℝ ∞ (fun u => X u (h_seq n u)) Set.univ :=
      hX_cd.comp (contDiff_id.prodMk (hh_cd n)).contDiffOn fun u _ => ⟨trivial, hmem_Ioo n u⟩
    exact contDiffOn_univ.mp h1
  -- Inductive uniform derivative bounds on `h_seq n` for all orders `m ≤ j + 1`!
  have hbounds : ∀ m : ℕ, m ≤ j + 1 →
      ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
        ∀ i ≤ m, ∀ n u, |iteratedDeriv i (h_seq n) u| ≤ B i := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => max |a| |b|, fun _ => le_trans (abs_nonneg a) (le_max_left _ _),
        fun i hi n u => ?_⟩
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      rw [iteratedDeriv_zero]
      have ⟨ha1, hb1⟩ := hh_mem n u
      rw [abs_le]
      constructor
      · linarith [neg_abs_le a, le_max_left |a| |b|]
      · linarith [le_abs_self b, le_max_right |a| |b|]
    | succ m ihm =>
      intro hm
      obtain ⟨B_prev, hB_prev_nn, hB_prev_bd⟩ := ihm (by omega)
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨fun i => if i = 0 then B_prev 0 else L,
          fun i => by dsimp only; split_ifs; exact hB_prev_nn 0; exact hL,
          fun i hi n u => ?_⟩
        cases i with
        | zero => simpa using hB_prev_bd 0 le_rfl n u
        | succ i =>
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [iteratedDeriv_one] using hh_lip n u
      · -- Order k = m + 1 ≥ 2
        set k := m + 1
        have hk2 : 2 ≤ k := by omega
        have hk_le : k ≤ j + 1 := hm
        let D_prev : ℝ := ∑ l ∈ Finset.range k, B_prev l
        have hD_prev_nn : 0 ≤ D_prev := Finset.sum_nonneg fun l _ => hB_prev_nn l
        have hD_prev_bd : ∀ l, 1 ≤ l → l < k → ∀ n u, |iteratedDeriv l (h_seq n) u| ≤ D_prev := by
          intro l _ hlk n u
          exact (hB_prev_bd l (by omega) n u).trans
            (Finset.single_le_sum (fun i _ => hB_prev_nn i) (Finset.mem_range.mpr hlk))
        -- Bound |deriv A_n u| ≤ D_A1
        let D_A1 : ℝ := max 1 (B_map + B_map * L)
        have hD_A1_ge1 : 1 ≤ D_A1 := le_max_left _ _
        have hA1_bd : ∀ n u, |deriv (fun v => X v (h_seq n v)) u| ≤ D_A1 := by
          intro n u
          have hd := hasDerivAt_comp_graph
            ((hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hmem_Ioo n u⟩)).differentiableAt (by simp))
            (((hh_cd n).differentiable (by simp) u).hasDerivAt)
          dsimp only [Function.uncurry] at hd
          rw [hd.deriv]
          have h1 : |pderivU (Function.uncurry X) (u, h_seq n u)| ≤ B_map :=
            hX_bd 1 0 le_rfl (by omega) u (h_seq n u) (hh_mem n u)
          have h2 : |pderivS (Function.uncurry X) (u, h_seq n u)| ≤ B_map :=
            hX_bd 0 1 le_rfl (by omega) u (h_seq n u) (hh_mem n u)
          have h3 : |deriv (h_seq n) u| ≤ L := hh_lip n u
          calc |pderivU (Function.uncurry X) (u, h_seq n u) +
                pderivS (Function.uncurry X) (u, h_seq n u) * deriv (h_seq n) u|
              ≤ |pderivU (Function.uncurry X) (u, h_seq n u)| +
                |pderivS (Function.uncurry X) (u, h_seq n u)| * |deriv (h_seq n) u| := by
                  rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ B_map + B_map * L := by gcongr
            _ ≤ D_A1 := le_max_right _ _
        -- Bound |iteratedDeriv l A_n u| ≤ D_A2 for 2 ≤ l < k
        have hA2_ex : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
            (2 ≤ l → l < k → ∀ n u, |iteratedDeriv l (fun v => X v (h_seq n v)) u| ≤ C) := by
          intro l
          by_cases hl : 2 ≤ l ∧ l < k
          · obtain ⟨C_l, hC_l, hsplit_l⟩ := iteratedDeriv_prod_graph_split l hl.1
            refine ⟨B_map * D_prev + C_l * B_map * (1 + D_prev) ^ l, by positivity,
              fun _ _ n u => ?_⟩
            have hs := hsplit_l (Function.uncurry X) hX_cd (h_seq n) (hh_cd n) (hmem_Ioo n)
              B_map D_prev hB_map hD_prev_nn u
              (fun p q h1 h2 => hX_bd p q h1 (by omega) u (h_seq n u) (hh_mem n u))
              (fun r hr1 hr2 => hD_prev_bd r hr1 (by omega) n u)
            dsimp only [Function.uncurry] at hs
            have hlead : |pderivS (Function.uncurry X) (u, h_seq n u) *
                iteratedDeriv l (h_seq n) u| ≤ B_map * D_prev := by
              rw [abs_mul]
              exact mul_le_mul (hX_bd 0 1 le_rfl (by omega) u (h_seq n u) (hh_mem n u))
                (hD_prev_bd l (by omega) hl.2 n u) (abs_nonneg _) hB_map
            have htri := abs_add_le
              (iteratedDeriv l (fun v => X v (h_seq n v)) u -
                pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv l (h_seq n) u)
              (pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv l (h_seq n) u)
            rw [sub_add_cancel] at htri
            linarith
          · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
        choose C_A2 hC_A2_nn hC_A2_bd using hA2_ex
        let D_A2 : ℝ := ∑ l ∈ Finset.range k, C_A2 l
        have hD_A2_nn : 0 ≤ D_A2 := Finset.sum_nonneg fun l _ => hC_A2_nn l
        have hA2_bd : ∀ l, 2 ≤ l → l < k → ∀ n u,
            |iteratedDeriv l (fun v => X v (h_seq n v)) u| ≤ D_A2 := fun l hl1 hl2 n u =>
          (hC_A2_bd l hl1 hl2 n u).trans
            (Finset.single_le_sum (fun i _ => hC_A2_nn i) (Finset.mem_range.mpr hl2))
        -- Order-k splitting constants
        obtain ⟨C_prod, hC_prod_nn, hsplit_prod⟩ := iteratedDeriv_prod_graph_split k hk2
        obtain ⟨C_comp, hC_comp_nn, hsplit_comp⟩ := iteratedDeriv_comp_split k hk2
        obtain ⟨q_k, hqk_lt1, hqk_bd⟩ := hcontr k hk2 hk_le
        let q' : ℝ := max 0 q_k
        have hq'_nn : 0 ≤ q' := le_max_left _ _
        have hq'_lt1 : q' < 1 := max_lt zero_lt_one hqk_lt1
        -- Remainder bound R_k
        let R_num : ℝ := C_prod * B_map * (1 + D_prev) ^ k +
            L * (C_prod * B_map * (1 + D_prev) ^ k) +
            C_comp * D_prev * D_A2 * (D_A1 + D_A2) ^ k
        have hR_num_nn : 0 ≤ R_num := by positivity
        let R_k : ℝ := R_num / δ ^ k
        have hR_k_nn : 0 ≤ R_k := by positivity
        -- Bound on initial iterate h_seq 0
        obtain ⟨B0_k, hB0_nn, hB0_bd⟩ := exists_bound_of_continuous_periodic
          (contDiff_iteratedDeriv_infty (hh_cd 0) k).continuous
          (iteratedDeriv_periodic (hh_per 0) k)
        let B_k : ℝ := max B0_k (R_k / (1 - q'))
        have hB_k_nn : 0 ≤ B_k := le_trans hB0_nn (le_max_left _ _)
        -- Prove ∀ n u, |iteratedDeriv k (h_seq n) u| ≤ B_k by induction on n!
        have hstep_bd : ∀ n u, |iteratedDeriv k (h_seq n) u| ≤ B_k := by
          intro n
          induction n with
          | zero => intro u; exact (hB0_bd u).trans (le_max_left _ _)
          | succ n ihn =>
            intro v
            obtain ⟨u, rfl⟩ := hA_surj n v
            have hA_pos : 0 < deriv (fun w => X w (h_seq n w)) u :=
              lt_of_lt_of_le hδ (hA_deriv n u)
            have hcomp_eq : (h_seq (n + 1) ∘ fun w => X w (h_seq n w)) =
                fun w => S w (h_seq n w) := funext (hstep n)
            rw [iteratedDeriv_step_eq hcomp_eq (ne_of_gt hA_pos)]
            have hremS := hsplit_prod (Function.uncurry S) hS_cd (h_seq n) (hh_cd n) (hmem_Ioo n)
              B_map D_prev hB_map hD_prev_nn u
              (fun p q h1 h2 => hS_bd p q h1 (by omega) u (h_seq n u) (hh_mem n u))
              (fun l hl1 hl2 => hD_prev_bd l hl1 hl2 n u)
            dsimp only [Function.uncurry] at hremS
            have hremX := hsplit_prod (Function.uncurry X) hX_cd (h_seq n) (hh_cd n) (hmem_Ioo n)
              B_map D_prev hB_map hD_prev_nn u
              (fun p q h1 h2 => hX_bd p q h1 (by omega) u (h_seq n u) (hh_mem n u))
              (fun l hl1 hl2 => hD_prev_bd l hl1 hl2 n u)
            dsimp only [Function.uncurry] at hremX
            have hremComp := hsplit_comp (h_seq (n + 1)) (fun w => X w (h_seq n w))
              (hh_cd (n + 1)) (hA_cd n) D_prev D_A1 D_A2 hD_prev_nn hD_A1_ge1 hD_A2_nn u
              (fun l hl1 hl2 => hD_prev_bd l (by omega) hl2 (n + 1) (X u (h_seq n u)))
              (hA1_bd n u)
              (fun l hl1 hl2 => hA2_bd l hl1 hl2 n u)
            have hcoeff : |(pderivS (Function.uncurry S) (u, h_seq n u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  pderivS (Function.uncurry X) (u, h_seq n u)) /
                deriv (fun w => X w (h_seq n w)) u ^ k| ≤ q' :=
              (hqk_bd n u).trans (le_max_right _ _)
            have hpow_ge : δ ^ k ≤ deriv (fun w => X w (h_seq n w)) u ^ k :=
              pow_le_pow_left₀ hδ.le (hA_deriv n u) k
            have hnum_le : |(iteratedDeriv k (fun w => S w (h_seq n w)) u -
                  pderivS (Function.uncurry S) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                (iteratedDeriv k (h_seq (n + 1) ∘ fun w => X w (h_seq n w)) u -
                  (iteratedDeriv k (h_seq (n + 1)) (X u (h_seq n u)) *
                    deriv (fun w => X w (h_seq n w)) u ^ k +
                    deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                      iteratedDeriv k (fun w => X w (h_seq n w)) u))| ≤ R_num := by
              have htri1 := abs_sub
                ((iteratedDeriv k (fun w => S w (h_seq n w)) u -
                  pderivS (Function.uncurry S) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                 deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u))
                (iteratedDeriv k (h_seq (n + 1) ∘ fun w => X w (h_seq n w)) u -
                  (iteratedDeriv k (h_seq (n + 1)) (X u (h_seq n u)) *
                    deriv (fun w => X w (h_seq n w)) u ^ k +
                    deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                      iteratedDeriv k (fun w => X w (h_seq n w)) u))
              have htri2 := abs_sub
                (iteratedDeriv k (fun w => S w (h_seq n w)) u -
                  pderivS (Function.uncurry S) (u, h_seq n u) * iteratedDeriv k (h_seq n) u)
                (deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u))
              have hmulX : |deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u)| ≤
                  L * (C_prod * B_map * (1 + D_prev) ^ k) := by
                rw [abs_mul]
                exact mul_le_mul (hh_lip (n + 1) (X u (h_seq n u))) hremX (abs_nonneg _) hL
              dsimp only [R_num]
              linarith
            have hrem_div : |((iteratedDeriv k (fun w => S w (h_seq n w)) u -
                  pderivS (Function.uncurry S) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                (iteratedDeriv k (h_seq (n + 1) ∘ fun w => X w (h_seq n w)) u -
                  (iteratedDeriv k (h_seq (n + 1)) (X u (h_seq n u)) *
                    deriv (fun w => X w (h_seq n w)) u ^ k +
                    deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                      iteratedDeriv k (fun w => X w (h_seq n w)) u))) /
                deriv (fun w => X w (h_seq n w)) u ^ k| ≤ R_k := by
              rw [abs_div, abs_of_pos (pow_pos hA_pos k)]
              exact (div_le_div_of_nonneg_right hnum_le (pow_pos hA_pos k).le).trans
                (div_le_div_of_nonneg_left hR_num_nn (pow_pos hδ k) hpow_ge)
            have hlead_le : |((pderivS (Function.uncurry S) (u, h_seq n u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  pderivS (Function.uncurry X) (u, h_seq n u)) /
                deriv (fun w => X w (h_seq n w)) u ^ k) * iteratedDeriv k (h_seq n) u| ≤
                q' * B_k := by
              rw [abs_mul]
              exact mul_le_mul hcoeff (ihn u) (abs_nonneg _) hq'_nn
            have htri := abs_add_le
              (((pderivS (Function.uncurry S) (u, h_seq n u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  pderivS (Function.uncurry X) (u, h_seq n u)) /
                deriv (fun w => X w (h_seq n w)) u ^ k) * iteratedDeriv k (h_seq n) u)
              (((iteratedDeriv k (fun w => S w (h_seq n w)) u -
                  pderivS (Function.uncurry S) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                  (iteratedDeriv k (fun w => X w (h_seq n w)) u -
                    pderivS (Function.uncurry X) (u, h_seq n u) * iteratedDeriv k (h_seq n) u) -
                (iteratedDeriv k (h_seq (n + 1) ∘ fun w => X w (h_seq n w)) u -
                  (iteratedDeriv k (h_seq (n + 1)) (X u (h_seq n u)) *
                    deriv (fun w => X w (h_seq n w)) u ^ k +
                    deriv (h_seq (n + 1)) (X u (h_seq n u)) *
                      iteratedDeriv k (fun w => X w (h_seq n w)) u))) /
                deriv (fun w => X w (h_seq n w)) u ^ k)
            have hqBk : q' * B_k + R_k ≤ B_k := by
              have h1 : R_k / (1 - q') ≤ B_k := le_max_right _ _
              have h1q : 0 < 1 - q' := sub_pos.mpr hq'_lt1
              have h2 : R_k ≤ B_k * (1 - q') := (div_le_iff₀ h1q).mp h1
              linarith
            linarith
        refine ⟨fun i => if i ≤ m then B_prev i else B_k,
          fun i => by dsimp only; split_ifs; exact hB_prev_nn i; exact hB_k_nn,
          fun i hi n u => ?_⟩
        dsimp only
        split_ifs with him
        · exact hB_prev_bd i him n u
        · have hik : i = k := by omega
          rw [hik]
          exact hstep_bd n u
  obtain ⟨B, hB_nn, hB_bd⟩ := hbounds (j + 1) le_rfl
  obtain ⟨hcd_lim, hunif, _⟩ := contDiff_of_tendstoUniformly_iteratedDeriv_bound j hB_nn
    (fun n => (hh_cd n).of_le (by simp)) hB_bd htend
  exact ⟨hcd_lim, hunif⟩

/-- **Qualitative `C^j` Fixed-Graph Theorem:**
If `X, S` are `C^∞` on an open strip `ℝ × Ioo a' b'` containing `ℝ × Icc a b`, `h₀` is a `C^∞`
starting graph, and for every `2 ≤ k ≤ j + 1` the `k`-th derivative contraction factor along
`M.graphTransform^[n] h₀` is uniformly bounded by some `q_k < 1`, then `M.fixedGraph.1` is `C^j`
and `iteratedDeriv i (M.graphTransform^[n] h₀).1 → iteratedDeriv i M.fixedGraph.1` uniformly for
every `i ≤ j`.
(Note: partial derivative bounds `B_map` on `ℝ × Icc a b` are deduced automatically from
`1`-periodicity and `ContDiffOn ℝ ∞`!) -/
theorem fixedGraph_contDiff_nat {a b a' b' : ℝ} (ha' : a' < a) (hb' : b < b')
    (M : StripMap a b)
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo a' b'))
    (j : ℕ)
    (h₀ : LipGraphSet a b M.L) (hh₀_cd : ContDiff ℝ ∞ h₀.1)
    (hcontr : ∀ k, 2 ≤ k → k ≤ j + 1 → ∃ q_k < 1, ∀ n u,
      let h := M.graphTransform^[n] h₀
      |(pderivS (Function.uncurry M.S) (u, h.1 u) -
          deriv (M.graphTransform h).1 (M.baseMap h u) *
            pderivS (Function.uncurry M.X) (u, h.1 u)) /
        (deriv (M.baseMap h) u) ^ k| ≤ q_k) :
    ContDiff ℝ j M.fixedGraph.1 ∧
    (∀ i ≤ j, TendstoUniformly (fun n => iteratedDeriv i (M.graphTransform^[n] h₀).1)
      (iteratedDeriv i M.fixedGraph.1) atTop) := by
  obtain ⟨B_X, hBX_nn, hBX_bd⟩ := exists_bound_iterPDeriv_strip ha' M.hab hb' hX_cd
    (Or.inr M.X_periodic) (j + 1)
  obtain ⟨B_S, hBS_nn, hBS_bd⟩ := exists_bound_iterPDeriv_strip ha' M.hab hb' hS_cd
    (Or.inl M.S_periodic) (j + 1)
  let B_map : ℝ := max B_X B_S
  have hiter_cd : ∀ n, ContDiff ℝ ∞ (M.graphTransform^[n] h₀).1 := by
    intro n
    induction n with
    | zero => simpa using hh₀_cd
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact (contDiff_graphTransform ha' hb' M hX_cd hS_cd _ ihn).2.2.2
  have hstep_eq : ∀ n u, (M.graphTransform^[n + 1] h₀).1 (M.X u ((M.graphTransform^[n] h₀).1 u)) =
      M.S u ((M.graphTransform^[n] h₀).1 u) := fun n u => by
    rw [Function.iterate_succ_apply']
    exact M.graphTransform_apply_baseMap (M.graphTransform^[n] h₀) u
  exact contDiff_nat_of_graph_iterates ha' hb' M.hL M.hδ_pos
    (le_trans hBX_nn (le_max_left _ _)) hX_cd hS_cd
    (fun p q h1 h2 u s hs => (hBX_bd p q h1 h2 u s hs).trans (le_max_left _ _))
    (fun p q h1 h2 u s hs => (hBS_bd p q h1 h2 u s hs).trans (le_max_right _ _))
    hiter_cd
    (fun n u => (M.graphTransform^[n] h₀).2.1 u)
    (fun n u => (M.graphTransform^[n] h₀).2.2.1 u)
    (fun n u => abs_deriv_le_of_lip ((hiter_cd n).differentiable (by simp))
      (M.graphTransform^[n] h₀).2.2.2 u)
    (fun n => M.baseMap_surjective (M.graphTransform^[n] h₀))
    (fun n u => (contDiff_graphTransform ha' hb' M hX_cd hS_cd _ (hiter_cd n)).2.1 u)
    hstep_eq
    (fun k hk1 hk2 => by
      obtain ⟨q_k, hq, hbd⟩ := hcontr k hk1 hk2
      refine ⟨q_k, hq, fun n u => ?_⟩
      rw [Function.iterate_succ_apply']
      exact hbd n u)
    (tendstoUniformly_iterate_fixedGraph M h₀)

/-! ### 3. Quantitative `O(μ^2)` `C^{48}` Centered Graph Estimate -/

/-- Bernoulli lower bound `(1 - x)^k ≥ 1 - k * x` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hkx : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Helper: `iteratedDeriv k (f + g) u = iteratedDeriv k f u + iteratedDeriv k g u` for `C^∞` `f, g`. -/
private lemma iteratedDeriv_add_infty {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ k u, iteratedDeriv k (fun v => f v + g v) u = iteratedDeriv k f u + iteratedDeriv k g u := by
  intro k
  induction k with
  | zero => intro u; simp [iteratedDeriv_zero]
  | succ k ihk =>
    intro u
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun v => f v + g v) = fun v => iteratedDeriv k f v + iteratedDeriv k g v from
        funext ihk]
    exact ((contDiff_iteratedDeriv_infty hf k).differentiable (by simp) u).hasDerivAt.add
      ((contDiff_iteratedDeriv_infty hg k).differentiable (by simp) u).hasDerivAt |>.deriv

/-- Helper: `iteratedDeriv k (c * f) u = c * iteratedDeriv k f u` for `C^∞` `f`. -/
private lemma iteratedDeriv_const_mul_infty (c : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ k u, iteratedDeriv k (fun v => c * f v) u = c * iteratedDeriv k f u := by
  intro k
  induction k with
  | zero => intro u; simp [iteratedDeriv_zero]
  | succ k ihk =>
    intro u
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun v => c * f v) = fun v => c * iteratedDeriv k f v from funext ihk]
    exact (((contDiff_iteratedDeriv_infty hf k).differentiable (by simp) u).hasDerivAt.const_mul c).deriv

/-- Helper: `iteratedDeriv k id u = 0` for `k ≥ 2`. -/
private lemma iteratedDeriv_id_ge_two {k : ℕ} (hk : 2 ≤ k) (u : ℝ) :
    iteratedDeriv k (fun v : ℝ => v) u = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [iteratedDeriv_succ', show deriv (fun v : ℝ => v) = fun _ => (1 : ℝ) from funext fun x => deriv_id x,
    iteratedDeriv_succ', show deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => (0 : ℝ) from funext fun _ => deriv_const _ _]
  change iteratedDeriv m (0 : ℝ → ℝ) u = 0
  rw [iteratedDeriv_const_zero]

/-- Base case `k = 0` of `centered_iterates_bound`: `|(M.graphTransform^[n] h₀).1 u| ≤ (C₀ / b₀) * μ^2`. -/
private lemma centered_iterates_bound_zero {d₀ b₀ C₀ : ℝ} (hd₀ : 0 < d₀) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) :
    ∃ μ_0 > 0,
      ∀ (μ : ℝ), 0 < μ → μ ≤ μ_0 →
        ∀ (M : StripMap (-d₀) d₀), M.L = μ ^ 2 →
          ∀ (U V : ℝ → ℝ) (e f : ℝ → ℝ → ℝ),
            (∀ u w, M.X u w = u + U w + e u w) →
            (∀ u w, M.S u w = w + μ * V w + f u w) →
            ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) →
            V 0 = 0 →
            (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) →
            (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀,
              |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) →
            (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
              |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3 ∧
              |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ C₀ * μ ^ 3) →
            let h₀ : LipGraphSet (-d₀) d₀ M.L :=
              mkLipGraph M.hL (fun _ => 0) (fun _ => rfl)
                (fun _ => ⟨by linarith, by linarith⟩)
                (fun _ _ => by simp; exact mul_nonneg M.hL (abs_nonneg _))
            ∀ n u, |(M.graphTransform^[n] h₀).1 u| ≤ (C₀ / b₀) * μ ^ 2 := by
  refine ⟨min 1 (min (1 / C₀) (1 / b₀)), by positivity,
    fun μ hμ hμ_le M _ U V e f _ hS hV_cd hV0 hV_deriv hUV_bd hef_bd => ?_⟩
  intro h₀ n
  have hμC₀ : μ * C₀ ≤ 1 := by
    have h1 : μ ≤ 1 / C₀ := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀ hC₀).mp h1
  have hμb₀ : b₀ * μ ≤ 1 := by
    have h1 : μ ≤ 1 / b₀ := hμ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have := (le_div_iff₀ hb₀).mp h1; linarith
  induction n with
  | zero =>
    intro u
    simp only [Function.iterate_zero, id_eq]
    change |(0 : ℝ)| ≤ C₀ / b₀ * μ ^ 2
    rw [abs_zero]; positivity
  | succ n ihn =>
    intro v
    rw [Function.iterate_succ_apply']
    set h := M.graphTransform^[n] h₀
    obtain ⟨u, rfl⟩ := M.baseMap_surjective h v
    rw [M.graphTransform_apply_baseMap h u, hS u (h.1 u)]
    have hw_mem : h.1 u ∈ Icc (-d₀) d₀ := h.2.2.1 u
    have hV_step : |h.1 u + μ * V (h.1 u)| ≤ (1 - b₀ * μ) * |h.1 u| := by
      have hV_diff : ∀ w ∈ Icc (-d₀) d₀, DifferentiableAt ℝ V w := fun w hw =>
        ((hV_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hw.1], by linarith [hw.2]⟩)).differentiableAt (by simp))
      rcases lt_trichotomy (h.1 u) 0 with hneg | hzero | hpos
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope V hneg
          (fun w hw => (hV_diff w ⟨by linarith [hw.1, hw_mem.1], by linarith [hw.2]⟩).continuousAt.continuousWithinAt)
          (fun w hw => (hV_diff w ⟨by linarith [hw.1, hw_mem.1], by linarith [hw.2]⟩).differentiableWithinAt)
        have hξ_mem : ξ ∈ Icc (-d₀) d₀ := ⟨by linarith [hξ.1, hw_mem.1], by linarith [hξ.2]⟩
        rw [hV0, zero_sub, zero_sub, eq_div_iff (by linarith : -h.1 u ≠ 0)] at hslope
        have hVeq : V (h.1 u) = deriv V ξ * h.1 u := by linarith
        rw [hVeq, show h.1 u + μ * (deriv V ξ * h.1 u) = (1 + μ * deriv V ξ) * h.1 u by ring, abs_mul]
        have hd_le : deriv V ξ ≤ -b₀ := hV_deriv ξ hξ_mem
        have hd_abs : |deriv V ξ| ≤ C₀ := by
          simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) ξ hξ_mem).2
        have hnonneg : 0 ≤ 1 + μ * deriv V ξ := by
          have := (abs_le.mp hd_abs).1
          nlinarith only [this, hμC₀, hμ]
        rw [abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hd_le, hμ]) (abs_nonneg _)
      · rw [hzero, hV0]; simp
      · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope V hpos
          (fun w hw => (hV_diff w ⟨by linarith [hw.1], by linarith [hw.2, hw_mem.2]⟩).continuousAt.continuousWithinAt)
          (fun w hw => (hV_diff w ⟨by linarith [hw.1], by linarith [hw.2, hw_mem.2]⟩).differentiableWithinAt)
        have hξ_mem : ξ ∈ Icc (-d₀) d₀ := ⟨by linarith [hξ.1], by linarith [hξ.2, hw_mem.2]⟩
        rw [hV0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope
        have hVeq : V (h.1 u) = deriv V ξ * h.1 u := by linarith
        rw [hVeq, show h.1 u + μ * (deriv V ξ * h.1 u) = (1 + μ * deriv V ξ) * h.1 u by ring, abs_mul]
        have hd_le : deriv V ξ ≤ -b₀ := hV_deriv ξ hξ_mem
        have hd_abs : |deriv V ξ| ≤ C₀ := by
          simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) ξ hξ_mem).2
        have hnonneg : 0 ≤ 1 + μ * deriv V ξ := by
          have := (abs_le.mp hd_abs).1
          nlinarith only [this, hμC₀, hμ]
        rw [abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hd_le, hμ]) (abs_nonneg _)
    have hf_le : |f u (h.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv, iterPDerivS] using (hef_bd 0 0 (by omega) u (h.1 u) hw_mem).2
    have htri := abs_add_le (h.1 u + μ * V (h.1 u)) (f u (h.1 u))
    have h1 : (1 - b₀ * μ) * |h.1 u| ≤ (1 - b₀ * μ) * (C₀ / b₀ * μ ^ 2) :=
      mul_le_mul_of_nonneg_left (ihn u) (by linarith)
    have h2 : (1 - b₀ * μ) * (C₀ / b₀ * μ ^ 2) + C₀ * μ ^ 3 = C₀ / b₀ * μ ^ 2 := by
      field_simp [ne_of_gt hb₀]; ring
    linarith

/-- One-step order-`k` (`2 ≤ k ≤ 49`) contraction inequality for a centered `StripMap`:
`|iteratedDeriv k (T h) (A_h u)| ≤ (1 - (b₀ / 2) * μ) * |iteratedDeriv k h u| + 2 * C_rem * μ^3`. -/
private lemma centered_iterates_k_step {d₀ b₀ C₀ D_prev : ℝ} (hd₀ : 0 < d₀) (hb₀ : 0 < b₀)
    (hC₀ : 0 < C₀) (hD_prev_ge1 : 1 ≤ D_prev) {k : ℕ} (hk2 : 2 ≤ k) (hk49 : k ≤ 49) :
    ∃ μ_step > 0, ∃ C_rem ≥ 0,
      ∀ (μ : ℝ), 0 < μ → μ ≤ μ_step →
        ∀ (M : StripMap (-d₀) d₀), M.L = μ ^ 2 →
          ∀ (U V : ℝ → ℝ) (e f : ℝ → ℝ → ℝ),
            (∀ u w, M.X u w = u + U w + e u w) →
            (∀ u w, M.S u w = w + μ * V w + f u w) →
            ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) →
            (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) →
            (∀ j ≤ 49, ∀ w ∈ Icc (-d₀) d₀,
              |iteratedDeriv j U w| ≤ C₀ ∧ |iteratedDeriv j V w| ≤ C₀) →
            ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
              |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3 ∧
              |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ C₀ * μ ^ 3) →
            ∀ (h : LipGraphSet (-d₀) d₀ M.L), ContDiff ℝ ∞ h.1 →
              (∀ l, 1 ≤ l → l < k → ∀ w, |iteratedDeriv l h.1 w| ≤ D_prev * μ ^ 2) →
              (∀ l, 1 ≤ l → l < k → ∀ w, |iteratedDeriv l (M.graphTransform h).1 w| ≤ D_prev * μ ^ 2) →
              ∀ u : ℝ,
                |iteratedDeriv k (M.graphTransform h).1 (M.baseMap h u)| ≤
                  (1 - (b₀ / 2) * μ) * |iteratedDeriv k h.1 u| + 2 * C_rem * μ ^ 3 := by
  have hAl_ex : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      (2 ≤ l → l < k →
        ∃ CU Ce : ℝ, 0 ≤ CU ∧ 0 ≤ Ce ∧
          (∀ {a' b' : ℝ} (F : ℝ → ℝ), ContDiffOn ℝ ∞ F (Ioo a' b') →
            ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ u, h u ∈ Ioo a' b') →
              ∀ (D_F D_h : ℝ), 0 ≤ D_F → 0 ≤ D_h → ∀ u,
                (∀ j, 2 ≤ j → j ≤ l → |iteratedDeriv j F (h u)| ≤ D_F) →
                (∀ r, 1 ≤ r → r < l → |iteratedDeriv r h u| ≤ D_h) →
                |iteratedDeriv l (F ∘ h) u - deriv F (h u) * iteratedDeriv l h u| ≤
                  CU * D_F * D_h ^ 2 * (1 + D_h) ^ l) ∧
          (∀ {a' b' : ℝ} (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ (Set.univ ×ˢ Ioo a' b') →
            ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ u, h u ∈ Ioo a' b') →
              ∀ (M_φ D_h : ℝ), 0 ≤ M_φ → 0 ≤ D_h → ∀ u,
                (∀ p q, 1 ≤ p + q → p + q ≤ l → |iterPDeriv p q φ (u, h u)| ≤ M_φ) →
                (∀ r, 1 ≤ r → r < l → |iteratedDeriv r h u| ≤ D_h) →
                |iteratedDeriv l (fun v => φ (v, h v)) u - pderivS φ (u, h u) * iteratedDeriv l h u| ≤
                  Ce * M_φ * (1 + D_h) ^ l) ∧
          C = 2 * C₀ * D_prev + CU * C₀ * D_prev ^ 2 * 2 ^ l + Ce * C₀ * 2 ^ l) := by
    intro l
    by_cases hl : 2 ≤ l ∧ l < k
    · obtain ⟨CU, hCU, hspU⟩ := iteratedDeriv_comp_small_inner_on l hl.1
      obtain ⟨Ce, hCe, hspe⟩ := iteratedDeriv_prod_graph_split l hl.1
      exact ⟨2 * C₀ * D_prev + CU * C₀ * D_prev ^ 2 * 2 ^ l + Ce * C₀ * 2 ^ l, by positivity,
        fun _ _ => ⟨CU, Ce, hCU, hCe, hspU, hspe, rfl⟩⟩
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose C_Al hC_Al_nn hC_Al_spec using hAl_ex
  let C_A2 : ℝ := ∑ l ∈ Finset.range k, C_Al l
  have hC_A2_nn : 0 ≤ C_A2 := Finset.sum_nonneg fun l _ => hC_Al_nn l
  obtain ⟨C_UVk, hC_UVk_nn, hsp_UVk⟩ := iteratedDeriv_comp_small_inner_on k hk2
  obtain ⟨C_efk, hC_efk_nn, hsp_efk⟩ := iteratedDeriv_prod_graph_split k hk2
  obtain ⟨C_compk, hC_compk_nn, hsp_compk⟩ := iteratedDeriv_comp_split k hk2
  let C_rem : ℝ :=
    (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) +
    (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) +
    C_compk * D_prev * C_A2 * 3 ^ k
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  let μ_step : ℝ := min 1 (min (1 / (2 * C₀))
    (min (1 / D_prev) (min (1 / (C_A2 + 1))
      (min (1 / (6 * (k : ℝ) * C₀)) (b₀ / (6 * ((k : ℝ) + 1) * C₀))))))
  have hμ_step_pos : 0 < μ_step := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨μ_step, hμ_step_pos, C_rem, hC_rem_nn,
    fun μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV_deriv hUV_bd he_cd hf_cd hef_bd
      h hh_cd hprev_h hprev_Th u => ?_⟩
  have hμ_1 : μ ≤ 1 := hμ_le.trans (min_le_left _ _)
  have hμ_2C₀ : μ ≤ 1 / (2 * C₀) := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_Dp : μ ≤ 1 / D_prev :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ_CA2 : μ ≤ 1 / (C_A2 + 1) :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμ_6kC₀ : μ ≤ 1 / (6 * (k : ℝ) * C₀) :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hμ_b₀ : μ ≤ b₀ / (6 * ((k : ℝ) + 1) * C₀) :=
    hμ_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.X = fun p => p.1 + U p.2 + Function.uncurry e p := by
      ext ⟨u', w'⟩; exact hX u' w'
    rw [heq]
    exact (contDiffOn_fst.add
      (hU_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2)).add he_cd
  have hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.S = fun p => p.2 + μ * V p.2 + Function.uncurry f p := by
      ext ⟨u', w'⟩; exact hS u' w'
    rw [heq]
    exact (contDiffOn_snd.add (contDiffOn_const.mul
      (hV_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2))).add hf_cd
  have hDp_μ2 : D_prev * μ ^ 2 ≤ 1 := by
    have h1 : D_prev * μ ≤ 1 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < D_prev)).mp hμ_Dp; linarith
    nlinarith only [h1, hμ, hμ_1]
  have hCA2_μ2 : C_A2 * μ ^ 2 ≤ 1 := by
    have h1 : (C_A2 + 1) * μ ≤ 1 := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < C_A2 + 1)).mp hμ_CA2; linarith
    nlinarith only [h1, hμ, hμ_1]
  have hμ_sq_le : μ ^ 2 ≤ μ := by nlinarith only [hμ, hμ_1]
  have hμ_cu_le : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ, hμ_1]
  have hμ_4_le : μ ^ 4 ≤ μ ^ 3 := by nlinarith only [hμ, hμ_1, pow_nonneg hμ.le 3]
  have hμ_5_le : μ ^ 5 ≤ μ ^ 3 :=
    calc μ ^ 5 = μ ^ 4 * μ := by ring
      _ ≤ μ ^ 3 * 1 := mul_le_mul hμ_4_le hμ_1 hμ.le (by positivity)
      _ = μ ^ 3 := mul_one _
  set Th := M.graphTransform h
  set A := M.baseMap h
  have hcd_all := contDiff_graphTransform (by linarith) (by linarith) M hX_cd hS_cd h hh_cd
  have hA_cd : ContDiff ℝ ∞ A := hcd_all.1
  have hTh_cd : ContDiff ℝ ∞ Th.1 := hcd_all.2.2.2
  have hw_mem : h.1 u ∈ Icc (-d₀) d₀ := h.2.2.1 u
  have hw_Ioo : ∀ w, h.1 w ∈ Ioo (-2 * d₀) (2 * d₀) := fun w =>
    ⟨by linarith [(h.2.2.1 w).1], by linarith [(h.2.2.1 w).2]⟩
  have hU_open : IsOpen (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hUh_cd : ContDiff ℝ ∞ (U ∘ h.1) :=
    contDiffOn_univ.mp (hU_cd.comp hh_cd.contDiffOn fun w _ => hw_Ioo w)
  have hVh_cd : ContDiff ℝ ∞ (V ∘ h.1) :=
    contDiffOn_univ.mp (hV_cd.comp hh_cd.contDiffOn fun w _ => hw_Ioo w)
  have heh_cd : ContDiff ℝ ∞ (fun w => e w (h.1 w)) :=
    contDiffOn_univ.mp (he_cd.comp (contDiff_id.prodMk hh_cd).contDiffOn fun w _ => ⟨trivial, hw_Ioo w⟩)
  have hfh_cd : ContDiff ℝ ∞ (fun w => f w (h.1 w)) :=
    contDiffOn_univ.mp (hf_cd.comp (contDiff_id.prodMk hh_cd).contDiffOn fun w _ => ⟨trivial, hw_Ioo w⟩)
  -- Partial derivatives of M.X and M.S at (u, h u)
  have hpX_s : pderivS (Function.uncurry M.X) (u, h.1 u) =
      deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u) := by
    change deriv (fun s => M.X u s) (h.1 u) = _
    have heq : (fun s => M.X u s) = fun s => (u + U s) + e u s := funext fun s => hX u s
    rw [heq]
    have hdU : HasDerivAt (fun s => u + U s) (deriv U (h.1 u)) (h.1 u) :=
      ((hU_cd.contDiffAt (isOpen_Ioo.mem_nhds (hw_Ioo u))).differentiableAt (by simp)).hasDerivAt.const_add u
    have hde : HasDerivAt (fun s => e u s) (pderivS (Function.uncurry e) (u, h.1 u)) (h.1 u) :=
      hasDerivAt_pderivS ((he_cd.contDiffAt (x := (u, h.1 u)) (hU_open.mem_nhds ⟨trivial, hw_Ioo u⟩)).differentiableAt (by simp))
    exact (hdU.add hde).deriv
  have hpX_u : pderivU (Function.uncurry M.X) (u, h.1 u) =
      1 + pderivU (Function.uncurry e) (u, h.1 u) := by
    change deriv (fun w => M.X w (h.1 u)) u = _
    have heq : (fun w => M.X w (h.1 u)) = fun w => (w + U (h.1 u)) + e w (h.1 u) :=
      funext fun w => hX w (h.1 u)
    rw [heq]
    have hdid : HasDerivAt (fun w => w + U (h.1 u)) 1 u := (hasDerivAt_id u).add_const _
    have hde : HasDerivAt (fun w => e w (h.1 u)) (pderivU (Function.uncurry e) (u, h.1 u)) u :=
      hasDerivAt_pderivU ((he_cd.contDiffAt (x := (u, h.1 u)) (hU_open.mem_nhds ⟨trivial, hw_Ioo u⟩)).differentiableAt (by simp))
    exact (hdid.add hde).deriv
  have hpS_s : pderivS (Function.uncurry M.S) (u, h.1 u) =
      1 + μ * deriv V (h.1 u) + pderivS (Function.uncurry f) (u, h.1 u) := by
    change deriv (fun s => M.S u s) (h.1 u) = _
    have heq : (fun s => M.S u s) = fun s => (s + μ * V s) + f u s := funext fun s => hS u s
    rw [heq]
    have hdV : HasDerivAt (fun s => s + μ * V s) (1 + μ * deriv V (h.1 u)) (h.1 u) :=
      (hasDerivAt_id (h.1 u)).add
        (((hV_cd.contDiffAt (isOpen_Ioo.mem_nhds (hw_Ioo u))).differentiableAt (by simp)).hasDerivAt.const_mul μ)
    have hdf : HasDerivAt (fun s => f u s) (pderivS (Function.uncurry f) (u, h.1 u)) (h.1 u) :=
      hasDerivAt_pderivS ((hf_cd.contDiffAt (x := (u, h.1 u)) (hU_open.mem_nhds ⟨trivial, hw_Ioo u⟩)).differentiableAt (by simp))
    exact (hdV.add hdf).deriv
  -- Derivative of A at u: |deriv A u - 1| ≤ 3 * C₀ * μ^2
  have hdh_le : |deriv h.1 u| ≤ μ ^ 2 := by
    rw [← hML]; exact abs_deriv_le_of_lip (hh_cd.differentiable (by simp)) h.2.2.2 u
  have hdTh_le : |deriv Th.1 (A u)| ≤ μ ^ 2 := by
    rw [← hML]; exact abs_deriv_le_of_lip (hTh_cd.differentiable (by simp)) Th.2.2.2 (A u)
  have hA_d_eq : deriv A u = pderivU (Function.uncurry M.X) (u, h.1 u) +
      pderivS (Function.uncurry M.X) (u, h.1 u) * deriv h.1 u :=
    (hasDerivAt_comp_graph
      ((hX_cd.contDiffAt (hU_open.mem_nhds ⟨trivial, hw_Ioo u⟩)).differentiableAt (by simp))
      ((hh_cd.differentiable (by simp) u).hasDerivAt)).deriv
  have hA_d_close : |deriv A u - 1| ≤ 3 * C₀ * μ ^ 2 := by
    rw [hA_d_eq, hpX_u, hpX_s]
    have hrew : 1 + pderivU (Function.uncurry e) (u, h.1 u) +
        (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)) * deriv h.1 u - 1 =
        pderivU (Function.uncurry e) (u, h.1 u) +
        deriv U (h.1 u) * deriv h.1 u +
        pderivS (Function.uncurry e) (u, h.1 u) * deriv h.1 u := by ring
    rw [hrew]
    have h1 : |pderivU (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 :=
      (hef_bd 1 0 (by omega) u (h.1 u) hw_mem).1
    have h2 : |deriv U (h.1 u)| ≤ C₀ := by
      simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hw_mem).1
    have h3 : |pderivS (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 :=
      (hef_bd 0 1 (by omega) u (h.1 u) hw_mem).1
    have ht1 := abs_add_le (pderivU (Function.uncurry e) (u, h.1 u) + deriv U (h.1 u) * deriv h.1 u)
      (pderivS (Function.uncurry e) (u, h.1 u) * deriv h.1 u)
    have ht2 := abs_add_le (pderivU (Function.uncurry e) (u, h.1 u)) (deriv U (h.1 u) * deriv h.1 u)
    have hm1 : |deriv U (h.1 u) * deriv h.1 u| ≤ C₀ * μ ^ 2 := by
      rw [abs_mul]; exact mul_le_mul h2 hdh_le (abs_nonneg _) hC₀.le
    have hm2 : |pderivS (Function.uncurry e) (u, h.1 u) * deriv h.1 u| ≤ C₀ * μ ^ 5 := by
      rw [abs_mul]
      calc _ ≤ (C₀ * μ ^ 3) * μ ^ 2 := mul_le_mul h3 hdh_le (abs_nonneg _) (by positivity)
        _ = C₀ * μ ^ 5 := by ring
    have hc3 : C₀ * μ ^ 3 ≤ C₀ * μ ^ 2 := mul_le_mul_of_nonneg_left hμ_cu_le hC₀.le
    have hc5 : C₀ * μ ^ 5 ≤ C₀ * μ ^ 2 :=
      mul_le_mul_of_nonneg_left (hμ_5_le.trans hμ_cu_le) hC₀.le
    linarith only [ht1, ht2, h1, hm1, hm2, hc3, hc5]
  have h3kC₀ : 3 * (k : ℝ) * C₀ * μ ^ 2 ≤ 1 / 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 6 * (k : ℝ) * C₀ * μ ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (k : ℝ) * C₀)).mp hμ_6kC₀; linarith
    have h2 : 3 * (k : ℝ) * C₀ * μ ^ 2 ≤ 3 * (k : ℝ) * C₀ * μ := by
      have : 0 ≤ 3 * (k : ℝ) * C₀ := by positivity
      exact mul_le_mul_of_nonneg_left hμ_sq_le this
    linarith only [h1, h2]
  have h3C₀ : 3 * C₀ * μ ^ 2 ≤ 1 / 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have h1 : 3 * C₀ * μ ^ 2 ≤ 3 * (k : ℝ) * C₀ * μ ^ 2 := by
      have : 0 ≤ 3 * C₀ * μ ^ 2 := by positivity
      nlinarith only [hk1, this]
    linarith only [h1, h3kC₀]
  have hA_d_ge : 1 - 3 * C₀ * μ ^ 2 ≤ deriv A u := by linarith only [(abs_le.mp hA_d_close).1]
  have hA_d_le2 : |deriv A u| ≤ 2 := by
    have h := abs_le.mp hA_d_close
    rw [abs_le]; constructor <;> linarith only [h.1, h.2, h3C₀]
  have hA_d_pos : 0 < deriv A u := by linarith only [hA_d_ge, h3C₀]
  have hA_pow_ge : 1 - 3 * (k : ℝ) * C₀ * μ ^ 2 ≤ deriv A u ^ k := by
    calc 1 - 3 * (k : ℝ) * C₀ * μ ^ 2
        = 1 - (k : ℝ) * (3 * C₀ * μ ^ 2) := by ring
      _ ≤ (1 - 3 * C₀ * μ ^ 2) ^ k := one_sub_mul_le_pow (by linarith only [h3C₀]) k
      _ ≤ deriv A u ^ k := pow_le_pow_left₀ (by linarith only [h3C₀]) hA_d_ge k
  have hA_pow_half : 1 / 2 ≤ deriv A u ^ k := by linarith only [hA_pow_ge, h3kC₀]
  -- Bound |iteratedDeriv l A u| ≤ C_A2 * μ^2 for 2 ≤ l < k
  have hA2_bd : ∀ l, 2 ≤ l → l < k → |iteratedDeriv l A u| ≤ C_A2 * μ ^ 2 := by
    intro l hl1 hl2
    obtain ⟨CU, Ce, hCU_nn, hCe_nn, hspU, hspe, hCl_eq⟩ := hC_Al_spec l hl1 hl2
    have hA_eq_fun : A = fun w => (w + (U ∘ h.1) w) + e w (h.1 w) := funext fun w => hX w (h.1 w)
    have hAl_split : iteratedDeriv l A u =
        iteratedDeriv l (U ∘ h.1) u + iteratedDeriv l (fun w => e w (h.1 w)) u := by
      rw [hA_eq_fun,
        iteratedDeriv_add_infty (f := fun w => w + (U ∘ h.1) w) (contDiff_id.add hUh_cd) heh_cd l u,
        iteratedDeriv_add_infty (f := fun w : ℝ => w) contDiff_id hUh_cd l u,
        iteratedDeriv_id_ge_two hl1 u, zero_add]
    have hU_rem := hspU U hU_cd h.1 hh_cd hw_Ioo C₀ (D_prev * μ ^ 2) hC₀.le (by positivity) u
      (fun j hj1 hj2 => (hUV_bd j (by omega) (h.1 u) hw_mem).1)
      (fun r hr1 hr2 => hprev_h r hr1 (by omega) u)
    have he_rem := hspe (Function.uncurry e) he_cd h.1 hh_cd hw_Ioo
      (C₀ * μ ^ 3) (D_prev * μ ^ 2) (by positivity) (by positivity) u
      (fun p q _ hpq => (hef_bd p q (by omega) u (h.1 u) hw_mem).1)
      (fun r hr1 hr2 => hprev_h r hr1 (by omega) u)
    dsimp only [Function.uncurry] at he_rem
    have hpow2 : (1 + D_prev * μ ^ 2) ^ l ≤ 2 ^ l :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hDp_μ2]) l
    have hlead_Al : |pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv l h.1 u| ≤
        2 * C₀ * D_prev * μ ^ 2 := by
      rw [hpX_s, abs_mul]
      have h1 : |deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)| ≤ 2 * C₀ := by
        have ha : |deriv U (h.1 u)| ≤ C₀ := by
          simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hw_mem).1
        have hb : |pderivS (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 :=
          (hef_bd 0 1 (by omega) u (h.1 u) hw_mem).1
        have htri := abs_add_le (deriv U (h.1 u)) (pderivS (Function.uncurry e) (u, h.1 u))
        have hμ3 : C₀ * μ ^ 3 ≤ C₀ := by
          have : μ ^ 3 ≤ 1 := (hμ_cu_le.trans hμ_sq_le).trans hμ_1
          nlinarith only [this, hC₀]
        linarith only [ha, hb, htri, hμ3]
      have h2 : |iteratedDeriv l h.1 u| ≤ D_prev * μ ^ 2 := hprev_h l (by omega) hl2 u
      calc _ ≤ (2 * C₀) * (D_prev * μ ^ 2) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 2 * C₀ * D_prev * μ ^ 2 := by ring
    have hAl_le_Cl : |iteratedDeriv l A u| ≤ C_Al l * μ ^ 2 := by
      have hrew : iteratedDeriv l A u =
          pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv l h.1 u +
          (iteratedDeriv l (U ∘ h.1) u - deriv U (h.1 u) * iteratedDeriv l h.1 u) +
          (iteratedDeriv l (fun w => e w (h.1 w)) u -
            pderivS (Function.uncurry e) (u, h.1 u) * iteratedDeriv l h.1 u) := by
        rw [hAl_split, hpX_s]; ring
      rw [hrew]
      have ht1 := abs_add_le
        (pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv l h.1 u +
          (iteratedDeriv l (U ∘ h.1) u - deriv U (h.1 u) * iteratedDeriv l h.1 u))
        (iteratedDeriv l (fun w => e w (h.1 w)) u -
          pderivS (Function.uncurry e) (u, h.1 u) * iteratedDeriv l h.1 u)
      have ht2 := abs_add_le
        (pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv l h.1 u)
        (iteratedDeriv l (U ∘ h.1) u - deriv U (h.1 u) * iteratedDeriv l h.1 u)
      have hU_le : CU * C₀ * (D_prev * μ ^ 2) ^ 2 * (1 + D_prev * μ ^ 2) ^ l ≤
          CU * C₀ * D_prev ^ 2 * 2 ^ l * μ ^ 2 := by
        have h1 : (D_prev * μ ^ 2) ^ 2 = D_prev ^ 2 * μ ^ 4 := by ring
        rw [h1]
        have hμ42 : μ ^ 4 ≤ μ ^ 2 := hμ_4_le.trans hμ_cu_le
        calc CU * C₀ * (D_prev ^ 2 * μ ^ 4) * (1 + D_prev * μ ^ 2) ^ l
            ≤ CU * C₀ * (D_prev ^ 2 * μ ^ 2) * 2 ^ l := by gcongr
          _ = CU * C₀ * D_prev ^ 2 * 2 ^ l * μ ^ 2 := by ring
      have he_le : Ce * (C₀ * μ ^ 3) * (1 + D_prev * μ ^ 2) ^ l ≤
          Ce * C₀ * 2 ^ l * μ ^ 2 := by
        calc Ce * (C₀ * μ ^ 3) * (1 + D_prev * μ ^ 2) ^ l
            ≤ Ce * (C₀ * μ ^ 2) * 2 ^ l := by gcongr
          _ = Ce * C₀ * 2 ^ l * μ ^ 2 := by ring
      rw [hCl_eq]
      have hsum_eq : (2 * C₀ * D_prev + CU * C₀ * D_prev ^ 2 * 2 ^ l + Ce * C₀ * 2 ^ l) * μ ^ 2 =
          2 * C₀ * D_prev * μ ^ 2 + CU * C₀ * D_prev ^ 2 * 2 ^ l * μ ^ 2 + Ce * C₀ * 2 ^ l * μ ^ 2 := by ring
      rw [hsum_eq]
      linarith only [ht1, ht2, hlead_Al, hU_rem, hU_le, he_rem, he_le]
    have hCl_CA2 : C_Al l ≤ C_A2 :=
      Finset.single_le_sum (fun i _ => hC_Al_nn i) (Finset.mem_range.mpr hl2)
    exact hAl_le_Cl.trans (mul_le_mul_of_nonneg_right hCl_CA2 (sq_nonneg μ))
  -- Apply master step identity at order k
  have hcomp_eq : (Th.1 ∘ A) = fun w => M.S w (h.1 w) :=
    funext fun w => M.graphTransform_apply_baseMap h w
  rw [iteratedDeriv_step_eq (X := M.X) hcomp_eq (ne_of_gt hA_d_pos)]
  -- 1. Contraction coefficient bound ≤ 1 - (b₀ / 2) * μ
  have hcontr_k : |(pderivS (Function.uncurry M.S) (u, h.1 u) -
      deriv Th.1 (A u) * pderivS (Function.uncurry M.X) (u, h.1 u)) / deriv A u ^ k| ≤
      1 - (b₀ / 2) * μ := by
    rw [abs_div, abs_of_pos (pow_pos hA_d_pos k)]
    have hnum_le : |pderivS (Function.uncurry M.S) (u, h.1 u) -
        deriv Th.1 (A u) * pderivS (Function.uncurry M.X) (u, h.1 u)| ≤
        1 - b₀ * μ + 3 * C₀ * μ ^ 2 := by
      rw [hpS_s, hpX_s]
      have hdV_le : deriv V (h.1 u) ≤ -b₀ := hV_deriv (h.1 u) hw_mem
      have hdV_abs : |deriv V (h.1 u)| ≤ C₀ := by
        simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hw_mem).2
      have h1V_nn : 0 ≤ 1 + μ * deriv V (h.1 u) := by
        have hμC : μ * C₀ ≤ 1 / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₀)).mp hμ_2C₀; linarith
        have hlo := (abs_le.mp hdV_abs).1
        nlinarith only [hμC, hlo, hμ]
      have h1V_le : |1 + μ * deriv V (h.1 u)| ≤ 1 - b₀ * μ := by
        rw [abs_of_nonneg h1V_nn]; nlinarith only [hdV_le, hμ]
      have hf_s : |pderivS (Function.uncurry f) (u, h.1 u)| ≤ C₀ * μ ^ 3 :=
        (hef_bd 0 1 (by omega) u (h.1 u) hw_mem).2
      have hX_s : |deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)| ≤ 2 * C₀ := by
        have ha : |deriv U (h.1 u)| ≤ C₀ := by
          simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hw_mem).1
        have hb : |pderivS (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 :=
          (hef_bd 0 1 (by omega) u (h.1 u) hw_mem).1
        have ht := abs_add_le (deriv U (h.1 u)) (pderivS (Function.uncurry e) (u, h.1 u))
        have hμ3 : C₀ * μ ^ 3 ≤ C₀ := by
          have : μ ^ 3 ≤ 1 := (hμ_cu_le.trans hμ_sq_le).trans hμ_1
          nlinarith only [this, hC₀]
        linarith only [ha, hb, ht, hμ3]
      have hThX : |deriv Th.1 (A u) * (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u))| ≤
          2 * C₀ * μ ^ 2 := by
        rw [abs_mul]
        calc _ ≤ μ ^ 2 * (2 * C₀) := mul_le_mul hdTh_le hX_s (abs_nonneg _) (sq_nonneg μ)
          _ = 2 * C₀ * μ ^ 2 := by ring
      have ht1 := abs_sub (1 + μ * deriv V (h.1 u) + pderivS (Function.uncurry f) (u, h.1 u))
        (deriv Th.1 (A u) * (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)))
      have ht2 := abs_add_le (1 + μ * deriv V (h.1 u)) (pderivS (Function.uncurry f) (u, h.1 u))
      have hc3 : C₀ * μ ^ 3 ≤ C₀ * μ ^ 2 := mul_le_mul_of_nonneg_left hμ_cu_le hC₀.le
      linarith only [ht1, ht2, h1V_le, hf_s, hc3, hThX]
    rw [div_le_iff₀ (pow_pos hA_d_pos k)]
    have h1_b : 0 ≤ 1 - (b₀ / 2) * μ := by
      have h0_mem : (0 : ℝ) ∈ Icc (-d₀) d₀ := ⟨by linarith, by linarith⟩
      have hbC : b₀ ≤ C₀ := by
        have h1' := hV_deriv 0 h0_mem
        have h2' : |deriv V 0| ≤ C₀ := by
          simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) 0 h0_mem).2
        linarith only [h1', (abs_le.mp h2').1]
      have hμC : μ * C₀ ≤ 1 / 2 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * C₀)).mp hμ_2C₀; linarith
      nlinarith only [hbC, hμC, hμ]
    have hprod_ge : (1 - (b₀ / 2) * μ) * (1 - 3 * (k : ℝ) * C₀ * μ ^ 2) ≤
        (1 - (b₀ / 2) * μ) * deriv A u ^ k :=
      mul_le_mul_of_nonneg_left hA_pow_ge h1_b
    have hkey : 3 * ((k : ℝ) + 1) * C₀ * μ ≤ b₀ / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * ((k : ℝ) + 1) * C₀)).mp hμ_b₀; linarith
    have hmul_key : 3 * ((k : ℝ) + 1) * C₀ * μ ^ 2 ≤ (b₀ / 2) * μ := by
      calc 3 * ((k : ℝ) + 1) * C₀ * μ ^ 2 = (3 * ((k : ℝ) + 1) * C₀ * μ) * μ := by ring
        _ ≤ (b₀ / 2) * μ := mul_le_mul_of_nonneg_right hkey hμ.le
    have h3term : 0 ≤ (b₀ / 2) * μ * (3 * (k : ℝ) * C₀ * μ ^ 2) := by positivity
    have hexp : (1 - (b₀ / 2) * μ) * (1 - 3 * (k : ℝ) * C₀ * μ ^ 2) =
        1 - (b₀ / 2) * μ - 3 * (k : ℝ) * C₀ * μ ^ 2 + (b₀ / 2) * μ * (3 * (k : ℝ) * C₀ * μ ^ 2) := by ring
    have hmul_exp : 3 * ((k : ℝ) + 1) * C₀ * μ ^ 2 = 3 * (k : ℝ) * C₀ * μ ^ 2 + 3 * C₀ * μ ^ 2 := by ring
    linarith only [hnum_le, hprod_ge, hmul_key, h3term, hexp, hmul_exp]
  -- 2. Order-k remainder bounds
  have hpow2k : (1 + D_prev * μ ^ 2) ^ k ≤ 2 ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hDp_μ2]) k
  have hremS_k : |iteratedDeriv k (fun w => M.S w (h.1 w)) u -
      pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u| ≤
      (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 := by
    have hS_eq_fun : (fun w => M.S w (h.1 w)) = fun w => (h.1 w + μ * (V ∘ h.1) w) + f w (h.1 w) :=
      funext fun w => hS w (h.1 w)
    have hSk : iteratedDeriv k (fun w => M.S w (h.1 w)) u =
        iteratedDeriv k h.1 u + μ * iteratedDeriv k (V ∘ h.1) u +
          iteratedDeriv k (fun w => f w (h.1 w)) u := by
      rw [hS_eq_fun,
        iteratedDeriv_add_infty (hh_cd.add (contDiff_const.mul hVh_cd)) hfh_cd k u,
        iteratedDeriv_add_infty hh_cd (contDiff_const.mul hVh_cd) k u,
        iteratedDeriv_const_mul_infty μ hVh_cd k u]
    rw [hSk, hpS_s]
    have hrew : iteratedDeriv k h.1 u + μ * iteratedDeriv k (V ∘ h.1) u +
        iteratedDeriv k (fun w => f w (h.1 w)) u -
        (1 + μ * deriv V (h.1 u) + pderivS (Function.uncurry f) (u, h.1 u)) *
          iteratedDeriv k h.1 u =
        μ * (iteratedDeriv k (V ∘ h.1) u - deriv V (h.1 u) * iteratedDeriv k h.1 u) +
        (iteratedDeriv k (fun w => f w (h.1 w)) u -
          pderivS (Function.uncurry f) (u, h.1 u) * iteratedDeriv k h.1 u) := by ring
    rw [hrew]
    have hVk := hsp_UVk V hV_cd h.1 hh_cd hw_Ioo C₀ (D_prev * μ ^ 2) hC₀.le (by positivity) u
      (fun j hj1 hj2 => (hUV_bd j (by omega) (h.1 u) hw_mem).2)
      (fun l hl1 hl2 => hprev_h l hl1 hl2 u)
    have hfk := hsp_efk (Function.uncurry f) hf_cd h.1 hh_cd hw_Ioo
      (C₀ * μ ^ 3) (D_prev * μ ^ 2) (by positivity) (by positivity) u
      (fun p q _ hpq => (hef_bd p q (by omega) u (h.1 u) hw_mem).2)
      (fun l hl1 hl2 => hprev_h l hl1 hl2 u)
    dsimp only [Function.uncurry] at hfk
    have ht := abs_add_le
      (μ * (iteratedDeriv k (V ∘ h.1) u - deriv V (h.1 u) * iteratedDeriv k h.1 u))
      (iteratedDeriv k (fun w => f w (h.1 w)) u -
        pderivS (Function.uncurry f) (u, h.1 u) * iteratedDeriv k h.1 u)
    have hV_le : |μ * (iteratedDeriv k (V ∘ h.1) u - deriv V (h.1 u) * iteratedDeriv k h.1 u)| ≤
        C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 := by
      rw [abs_mul, abs_of_pos hμ]
      have h1 : (D_prev * μ ^ 2) ^ 2 = D_prev ^ 2 * μ ^ 4 := by ring
      calc μ * |iteratedDeriv k (V ∘ h.1) u - deriv V (h.1 u) * iteratedDeriv k h.1 u|
          ≤ μ * (C_UVk * C₀ * (D_prev * μ ^ 2) ^ 2 * (1 + D_prev * μ ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left hVk hμ.le
        _ = C_UVk * C₀ * D_prev ^ 2 * μ ^ 5 * (1 + D_prev * μ ^ 2) ^ k := by rw [h1]; ring
        _ ≤ C_UVk * C₀ * D_prev ^ 2 * μ ^ 3 * 2 ^ k := by gcongr
        _ = C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 := by ring
    have hf_le : |iteratedDeriv k (fun w => f w (h.1 w)) u -
        pderivS (Function.uncurry f) (u, h.1 u) * iteratedDeriv k h.1 u| ≤
        C_efk * C₀ * 2 ^ k * μ ^ 3 := by
      calc _ ≤ C_efk * (C₀ * μ ^ 3) * (1 + D_prev * μ ^ 2) ^ k := hfk
        _ ≤ C_efk * (C₀ * μ ^ 3) * 2 ^ k := by gcongr
        _ = C_efk * C₀ * 2 ^ k * μ ^ 3 := by ring
    have hsum_eq : (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 =
        C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 + C_efk * C₀ * 2 ^ k * μ ^ 3 := by ring
    rw [hsum_eq]; linarith only [ht, hV_le, hf_le]
  have hremX_k : |deriv Th.1 (A u) *
      (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u)| ≤
      (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 := by
    have hA_eq_fun : A = fun w => (w + (U ∘ h.1) w) + e w (h.1 w) := funext fun w => hX w (h.1 w)
    have hAk : iteratedDeriv k A u =
        iteratedDeriv k (U ∘ h.1) u + iteratedDeriv k (fun w => e w (h.1 w)) u := by
      rw [hA_eq_fun,
        iteratedDeriv_add_infty (f := fun w => w + (U ∘ h.1) w) (contDiff_id.add hUh_cd) heh_cd k u,
        iteratedDeriv_add_infty (f := fun w : ℝ => w) contDiff_id hUh_cd k u,
        iteratedDeriv_id_ge_two hk2 u, zero_add]
    have hUk := hsp_UVk U hU_cd h.1 hh_cd hw_Ioo C₀ (D_prev * μ ^ 2) hC₀.le (by positivity) u
      (fun j hj1 hj2 => (hUV_bd j (by omega) (h.1 u) hw_mem).1)
      (fun l hl1 hl2 => hprev_h l hl1 hl2 u)
    have hek := hsp_efk (Function.uncurry e) he_cd h.1 hh_cd hw_Ioo
      (C₀ * μ ^ 3) (D_prev * μ ^ 2) (by positivity) (by positivity) u
      (fun p q _ hpq => (hef_bd p q (by omega) u (h.1 u) hw_mem).1)
      (fun l hl1 hl2 => hprev_h l hl1 hl2 u)
    dsimp only [Function.uncurry] at hek
    have hX_inner : |iteratedDeriv k A u -
        pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u| ≤
        (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 := by
      rw [hAk, hpX_s]
      have hrew : iteratedDeriv k (U ∘ h.1) u + iteratedDeriv k (fun w => e w (h.1 w)) u -
          (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)) * iteratedDeriv k h.1 u =
          (iteratedDeriv k (U ∘ h.1) u - deriv U (h.1 u) * iteratedDeriv k h.1 u) +
          (iteratedDeriv k (fun w => e w (h.1 w)) u -
            pderivS (Function.uncurry e) (u, h.1 u) * iteratedDeriv k h.1 u) := by ring
      rw [hrew]
      have ht := abs_add_le
        (iteratedDeriv k (U ∘ h.1) u - deriv U (h.1 u) * iteratedDeriv k h.1 u)
        (iteratedDeriv k (fun w => e w (h.1 w)) u -
          pderivS (Function.uncurry e) (u, h.1 u) * iteratedDeriv k h.1 u)
      have hU_le : C_UVk * C₀ * (D_prev * μ ^ 2) ^ 2 * (1 + D_prev * μ ^ 2) ^ k ≤
          C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 := by
        have h1 : (D_prev * μ ^ 2) ^ 2 = D_prev ^ 2 * μ ^ 4 := by ring
        rw [h1]
        calc C_UVk * C₀ * (D_prev ^ 2 * μ ^ 4) * (1 + D_prev * μ ^ 2) ^ k
            ≤ C_UVk * C₀ * (D_prev ^ 2 * μ ^ 3) * 2 ^ k := by gcongr
          _ = C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 := by ring
      have he_le : C_efk * (C₀ * μ ^ 3) * (1 + D_prev * μ ^ 2) ^ k ≤
          C_efk * C₀ * 2 ^ k * μ ^ 3 := by
        calc _ ≤ C_efk * (C₀ * μ ^ 3) * 2 ^ k := by gcongr
          _ = C_efk * C₀ * 2 ^ k * μ ^ 3 := by ring
      have hsum_eq : (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 =
          C_UVk * C₀ * D_prev ^ 2 * 2 ^ k * μ ^ 3 + C_efk * C₀ * 2 ^ k * μ ^ 3 := by ring
      rw [hsum_eq]; linarith only [ht, hUk, hU_le, hek, he_le]
    rw [abs_mul]
    calc |deriv Th.1 (A u)| * |iteratedDeriv k A u -
            pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u|
        ≤ 1 * ((C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3) :=
          mul_le_mul (hdTh_le.trans (hμ_sq_le.trans hμ_1)) hX_inner (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hremComp_k : |iteratedDeriv k (Th.1 ∘ A) u -
      (iteratedDeriv k Th.1 (A u) * deriv A u ^ k + deriv Th.1 (A u) * iteratedDeriv k A u)| ≤
      C_compk * D_prev * C_A2 * 3 ^ k * μ ^ 3 := by
    have hc := hsp_compk Th.1 A hTh_cd hA_cd (D_prev * μ ^ 2) 2 (C_A2 * μ ^ 2)
      (by positivity) (by norm_num) (by positivity) u
      (fun l hl1 hl2 => hprev_Th l (by omega) hl2 (A u))
      hA_d_le2 hA2_bd
    have hpow3 : (2 + C_A2 * μ ^ 2) ^ k ≤ 3 ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hCA2_μ2]) k
    calc _ ≤ C_compk * (D_prev * μ ^ 2) * (C_A2 * μ ^ 2) * (2 + C_A2 * μ ^ 2) ^ k := hc
      _ = C_compk * D_prev * C_A2 * μ ^ 4 * (2 + C_A2 * μ ^ 2) ^ k := by ring
      _ ≤ C_compk * D_prev * C_A2 * μ ^ 3 * 3 ^ k := by gcongr
      _ = C_compk * D_prev * C_A2 * 3 ^ k * μ ^ 3 := by ring
  have hnum_tot : |(iteratedDeriv k (fun w => M.S w (h.1 w)) u -
        pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u) -
      deriv Th.1 (A u) *
        (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u) -
      (iteratedDeriv k (Th.1 ∘ A) u -
        (iteratedDeriv k Th.1 (A u) * deriv A u ^ k +
          deriv Th.1 (A u) * iteratedDeriv k A u))| ≤ C_rem * μ ^ 3 := by
    have ht1 := abs_sub
      ((iteratedDeriv k (fun w => M.S w (h.1 w)) u -
        pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u) -
       deriv Th.1 (A u) *
        (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u))
      (iteratedDeriv k (Th.1 ∘ A) u -
        (iteratedDeriv k Th.1 (A u) * deriv A u ^ k +
          deriv Th.1 (A u) * iteratedDeriv k A u))
    have ht2 := abs_sub
      (iteratedDeriv k (fun w => M.S w (h.1 w)) u -
        pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u)
      (deriv Th.1 (A u) *
        (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u))
    have hrem_eq : C_rem * μ ^ 3 =
        (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 +
        (C_UVk * C₀ * D_prev ^ 2 * 2 ^ k + C_efk * C₀ * 2 ^ k) * μ ^ 3 +
        C_compk * D_prev * C_A2 * 3 ^ k * μ ^ 3 := by dsimp only [C_rem]; ring
    rw [hrem_eq]; linarith only [ht1, ht2, hremS_k, hremX_k, hremComp_k]
  have hdiv_tot : |((iteratedDeriv k (fun w => M.S w (h.1 w)) u -
        pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u) -
      deriv Th.1 (A u) *
        (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u) -
      (iteratedDeriv k (Th.1 ∘ A) u -
        (iteratedDeriv k Th.1 (A u) * deriv A u ^ k +
          deriv Th.1 (A u) * iteratedDeriv k A u))) / deriv A u ^ k| ≤
      2 * C_rem * μ ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos hA_d_pos k)]
    calc _ ≤ (C_rem * μ ^ 3) / deriv A u ^ k :=
          div_le_div_of_nonneg_right hnum_tot (pow_pos hA_d_pos k).le
      _ ≤ (C_rem * μ ^ 3) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hA_pow_half
      _ = 2 * C_rem * μ ^ 3 := by ring
  have hlead_tot : |((pderivS (Function.uncurry M.S) (u, h.1 u) -
      deriv Th.1 (A u) * pderivS (Function.uncurry M.X) (u, h.1 u)) / deriv A u ^ k) *
      iteratedDeriv k h.1 u| ≤ (1 - (b₀ / 2) * μ) * |iteratedDeriv k h.1 u| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcontr_k (abs_nonneg _)
  have htri := abs_add_le
    (((pderivS (Function.uncurry M.S) (u, h.1 u) -
      deriv Th.1 (A u) * pderivS (Function.uncurry M.X) (u, h.1 u)) / deriv A u ^ k) *
      iteratedDeriv k h.1 u)
    (((iteratedDeriv k (fun w => M.S w (h.1 w)) u -
        pderivS (Function.uncurry M.S) (u, h.1 u) * iteratedDeriv k h.1 u) -
      deriv Th.1 (A u) *
        (iteratedDeriv k A u - pderivS (Function.uncurry M.X) (u, h.1 u) * iteratedDeriv k h.1 u) -
      (iteratedDeriv k (Th.1 ∘ A) u -
        (iteratedDeriv k Th.1 (A u) * deriv A u ^ k +
          deriv Th.1 (A u) * iteratedDeriv k A u))) / deriv A u ^ k)
  linarith only [htri, hlead_tot, hdiv_tot]

/-- Inductive uniform `O(μ^2)` bounds on all iterates from `h₀ ≡ 0` up to order `m ≤ 49`. -/
private lemma centered_iterates_bound {d₀ b₀ C₀ : ℝ} (hd₀ : 0 < d₀) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) :
    ∀ (m : ℕ), m ≤ 49 →
      ∃ μ_m > 0, ∃ K : ℕ → ℝ, (∀ k, 0 ≤ K k) ∧
        ∀ (μ : ℝ), 0 < μ → μ ≤ μ_m →
          ∀ (M : StripMap (-d₀) d₀), M.L = μ ^ 2 →
            ∀ (U V : ℝ → ℝ) (e f : ℝ → ℝ → ℝ),
              (∀ u w, M.X u w = u + U w + e u w) →
              (∀ u w, M.S u w = w + μ * V w + f u w) →
              ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) →
              ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) →
              V 0 = 0 →
              (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) →
              (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀,
                |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) →
              ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
              ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
              (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
                |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3 ∧
                |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ C₀ * μ ^ 3) →
              let h₀ : LipGraphSet (-d₀) d₀ M.L :=
                mkLipGraph M.hL (fun _ => 0) (fun _ => rfl)
                  (fun _ => ⟨by linarith, by linarith⟩)
                  (fun _ _ => by simp; exact mul_nonneg M.hL (abs_nonneg _))
              ∀ k ≤ m, ∀ n u, |iteratedDeriv k (M.graphTransform^[n] h₀).1 u| ≤ K k * μ ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro _
    obtain ⟨μ_0, hμ_0, hbd0⟩ := centered_iterates_bound_zero hd₀ hb₀ hC₀
    refine ⟨μ_0, hμ_0, fun _ => C₀ / b₀, fun _ => by positivity,
      fun μ hμ hμ_le M hML U V e f hX hS _ hV_cd hV0 hV_deriv hUV_bd _ _ hef_bd => ?_⟩
    intro h₀ k hk n u
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    rw [iteratedDeriv_zero]
    exact hbd0 μ hμ hμ_le M hML U V e f hX hS hV_cd hV0 hV_deriv hUV_bd hef_bd n u
  | succ m ihm =>
    intro hm
    obtain ⟨μ_prev, hμ_prev_pos, K_prev, hK_prev_nn, hK_prev_bd⟩ := ihm (by omega)
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨μ_prev, hμ_prev_pos, fun k => if k = 0 then K_prev 0 else 1,
        fun k => by dsimp only; split_ifs; exact hK_prev_nn 0; exact zero_le_one,
        fun μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd he_cd hf_cd hef_bd => ?_⟩
      intro h₀ k hk n u
      have hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
        have heq : Function.uncurry M.X = fun p => p.1 + U p.2 + Function.uncurry e p := by
          ext ⟨u', w'⟩; exact hX u' w'
        rw [heq]
        exact (contDiffOn_fst.add
          (hU_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2)).add he_cd
      have hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
        have heq : Function.uncurry M.S = fun p => p.2 + μ * V p.2 + Function.uncurry f p := by
          ext ⟨u', w'⟩; exact hS u' w'
        rw [heq]
        exact (contDiffOn_snd.add (contDiffOn_const.mul
          (hV_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2))).add hf_cd
      have hiter_cd : ∀ r, ContDiff ℝ ∞ (M.graphTransform^[r] h₀).1 := by
        intro r
        induction r with
        | zero => exact contDiff_const
        | succ r ihr =>
          rw [Function.iterate_succ_apply']
          exact (contDiff_graphTransform (by linarith) (by linarith) M hX_cd hS_cd _ ihr).2.2.2
      cases k with
      | zero =>
        simpa using hK_prev_bd μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd
          he_cd hf_cd hef_bd 0 le_rfl n u
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Nat.succ_ne_zero, ↓reduceIte, one_mul]
        change |iteratedDeriv 1 (M.graphTransform^[n] h₀).1 u| ≤ μ ^ 2
        rw [iteratedDeriv_one, ← hML]
        exact abs_deriv_le_of_lip ((hiter_cd n).differentiable (by simp))
          (M.graphTransform^[n] h₀).2.2.2 u
    · set k := m + 1
      have hk2 : 2 ≤ k := by omega
      let D_prev : ℝ := (∑ l ∈ Finset.range k, K_prev l) + 1
      have hD_prev_ge1 : 1 ≤ D_prev := by
        have : 0 ≤ ∑ l ∈ Finset.range k, K_prev l := Finset.sum_nonneg fun l _ => hK_prev_nn l
        linarith
      obtain ⟨μ_step, hμ_step_pos, C_rem, hC_rem_nn, hstep_k⟩ :=
        centered_iterates_k_step hd₀ hb₀ hC₀ hD_prev_ge1 hk2 hm
      let μ_new : ℝ := min μ_prev (min μ_step (1 / b₀))
      have hμ_new_pos : 0 < μ_new := by positivity
      let K_k : ℝ := max 1 (4 * C_rem / b₀)
      have hK_k_nn : 0 ≤ K_k := le_trans zero_le_one (le_max_left _ _)
      refine ⟨μ_new, hμ_new_pos, fun r => if r ≤ m then K_prev r else K_k,
        fun r => by dsimp only; split_ifs; exact hK_prev_nn r; exact hK_k_nn,
        fun μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd he_cd hf_cd hef_bd => ?_⟩
      intro h₀ r hr
      have hμ_prev : μ ≤ μ_prev := hμ_le.trans (min_le_left _ _)
      have hμ_step : μ ≤ μ_step := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hμ_b₀ : b₀ * μ ≤ 1 := by
        have h1 : μ ≤ 1 / b₀ := hμ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have := (le_div_iff₀ hb₀).mp h1; linarith
      by_cases hrm : r ≤ m
      · simp only [hrm, ↓reduceIte]
        exact hK_prev_bd μ hμ hμ_prev M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd
          he_cd hf_cd hef_bd r hrm
      · have hrk : r = k := by omega
        subst hrk
        simp only [hrm, ↓reduceIte]
        have hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
          have heq : Function.uncurry M.X = fun p => p.1 + U p.2 + Function.uncurry e p := by
            ext ⟨u', w'⟩; exact hX u' w'
          rw [heq]
          exact (contDiffOn_fst.add
            (hU_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2)).add he_cd
        have hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
          have heq : Function.uncurry M.S = fun p => p.2 + μ * V p.2 + Function.uncurry f p := by
            ext ⟨u', w'⟩; exact hS u' w'
          rw [heq]
          exact (contDiffOn_snd.add (contDiffOn_const.mul
            (hV_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2))).add hf_cd
        have hiter_cd : ∀ n, ContDiff ℝ ∞ (M.graphTransform^[n] h₀).1 := by
          intro n
          induction n with
          | zero => exact contDiff_const
          | succ n ihn =>
            rw [Function.iterate_succ_apply']
            exact (contDiff_graphTransform (by linarith) (by linarith) M hX_cd hS_cd _ ihn).2.2.2
        have hprev : ∀ l, 1 ≤ l → l < k → ∀ n w,
            |iteratedDeriv l (M.graphTransform^[n] h₀).1 w| ≤ D_prev * μ ^ 2 := by
          intro l _ hlk n w
          have h1 := hK_prev_bd μ hμ hμ_prev M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd
            he_cd hf_cd hef_bd l (by omega) n w
          have h2 : K_prev l ≤ D_prev := by
            have := Finset.single_le_sum (fun i _ => hK_prev_nn i) (Finset.mem_range.mpr hlk)
            dsimp only [D_prev]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg μ))
        intro n
        induction n with
        | zero =>
          intro u
          simp only [Function.iterate_zero, id_eq]
          change |iteratedDeriv k (0 : ℝ → ℝ) u| ≤ K_k * μ ^ 2
          rw [iteratedDeriv_const_zero, abs_zero]; positivity
        | succ n ihn =>
          intro v
          rw [Function.iterate_succ_apply']
          set h := M.graphTransform^[n] h₀
          obtain ⟨u, rfl⟩ := M.baseMap_surjective h v
          have hstep := hstep_k μ hμ hμ_step M hML U V e f hX hS hU_cd hV_cd hV_deriv hUV_bd
            he_cd hf_cd hef_bd h (hiter_cd n)
            (fun l hl1 hl2 w => hprev l hl1 hl2 n w)
            (fun l hl1 hl2 w => by
              simpa only [h, ← Function.iterate_succ_apply'] using hprev l hl1 hl2 (n + 1) w) u
          have h1_b : 0 ≤ 1 - (b₀ / 2) * μ := by linarith
          have hmul_ih : (1 - (b₀ / 2) * μ) * |iteratedDeriv k h.1 u| ≤
              (1 - (b₀ / 2) * μ) * (K_k * μ ^ 2) :=
            mul_le_mul_of_nonneg_left (ihn u) h1_b
          have hKk_ge : 4 * C_rem / b₀ ≤ K_k := le_max_right _ _
          have h2rem : 2 * C_rem ≤ (b₀ / 2) * K_k := by
            have := (div_le_iff₀ hb₀).mp hKk_ge; linarith
          have h2rem_μ : 2 * C_rem * μ ^ 3 ≤ (b₀ / 2) * K_k * μ ^ 3 :=
            mul_le_mul_of_nonneg_right h2rem (pow_nonneg hμ.le 3)
          have hfin_eq : (1 - (b₀ / 2) * μ) * (K_k * μ ^ 2) + (b₀ / 2) * K_k * μ ^ 3 = K_k * μ ^ 2 := by ring
          linarith only [hstep, hmul_ih, h2rem_μ, hfin_eq]

/-- **Quantitative `O(μ^2)` `C^{48}` Centered Graph Estimate (`eq:dioph-graph`):**
Given `0 < d₀`, `0 < b₀`, `0 < C₀`, there exist `μ₀ > 0` and `C_48 > 0` (depending ONLY on
`d₀, b₀, C₀`) such that for any `0 < μ ≤ μ₀` and any centered `StripMap (-d₀) d₀` with `M.L = μ^2`,
`M.fixedGraph.1` is `C^{48}` and `|iteratedDeriv k M.fixedGraph.1 u| ≤ C_48 * μ^2` for all `k ≤ 48`. -/
theorem centered_fixedGraph_C48_bound {d₀ b₀ C₀ : ℝ} (hd₀ : 0 < d₀) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) :
    ∃ μ₀ > 0, ∃ C_48 > 0,
      ∀ (μ : ℝ), 0 < μ → μ ≤ μ₀ →
        ∀ (M : StripMap (-d₀) d₀), M.L = μ ^ 2 →
          ∀ (U V : ℝ → ℝ) (e f : ℝ → ℝ → ℝ),
            (∀ u w, M.X u w = u + U w + e u w) →
            (∀ u w, M.S u w = w + μ * V w + f u w) →
            ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) →
            V 0 = 0 →
            (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) →
            (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀,
              |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) →
            ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
              |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3 ∧
              |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ C₀ * μ ^ 3) →
            ContDiff ℝ 48 M.fixedGraph.1 ∧
            (∀ k ≤ 48, ∀ u, |iteratedDeriv k M.fixedGraph.1 u| ≤ C_48 * μ ^ 2) := by
  obtain ⟨μ₀, hμ₀, K, hK_nn, hK_bd⟩ := centered_iterates_bound hd₀ hb₀ hC₀ 49 le_rfl
  let C_48 : ℝ := (∑ k ∈ Finset.range 49, K k) + 1
  have hC48_pos : 0 < C_48 := by
    have : 0 ≤ ∑ k ∈ Finset.range 49, K k := Finset.sum_nonneg fun k _ => hK_nn k
    linarith
  refine ⟨μ₀, hμ₀, C_48, hC48_pos,
    fun μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd he_cd hf_cd hef_bd => ?_⟩
  let h₀ : LipGraphSet (-d₀) d₀ M.L :=
    mkLipGraph M.hL (fun _ => 0) (fun _ => rfl)
      (fun _ => ⟨by linarith, by linarith⟩)
      (fun _ _ => by simp; exact mul_nonneg M.hL (abs_nonneg _))
  have hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.X = fun p => p.1 + U p.2 + Function.uncurry e p := by
      ext ⟨u', w'⟩; exact hX u' w'
    rw [heq]
    exact (contDiffOn_fst.add
      (hU_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2)).add he_cd
  have hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.S = fun p => p.2 + μ * V p.2 + Function.uncurry f p := by
      ext ⟨u', w'⟩; exact hS u' w'
    rw [heq]
    exact (contDiffOn_snd.add (contDiffOn_const.mul
      (hV_cd.comp (contDiffOn_snd (s := Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀))) fun _ hp => hp.2))).add hf_cd
  have hiter_cd : ∀ n, ContDiff ℝ ∞ (M.graphTransform^[n] h₀).1 := by
    intro n
    induction n with
    | zero => exact contDiff_const
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact (contDiff_graphTransform (by linarith) (by linarith) M hX_cd hS_cd _ ihn).2.2.2
  have hbd := hK_bd μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd
    he_cd hf_cd hef_bd
  obtain ⟨hcd48, _, hbd48⟩ := contDiff_of_tendstoUniformly_iteratedDeriv_bound 48
    (B := fun i => K i * μ ^ 2) (fun i => mul_nonneg (hK_nn i) (sq_nonneg μ))
    (fun n => (hiter_cd n).of_le (by simp)) hbd
    (tendstoUniformly_iterate_fixedGraph M h₀)
  refine ⟨hcd48, fun k hk u => ?_⟩
  have hK_le : K k ≤ C_48 := by
    have h1 := Finset.single_le_sum (fun i _ => hK_nn i) (Finset.mem_range.mpr (by omega : k < 49))
    dsimp only [C_48]; linarith
  exact (hbd48 k hk u).trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg μ))

/-! ### 4. `m`-th Iterate `C^∞` Upgrade from `C^1`-Conjugacy to Translation -/

/-- The 2D strip map `F(u, s) = (M.X u s, M.S u s)`. -/
def stripStep {a b : ℝ} (M : StripMap a b) (p : ℝ × ℝ) : ℝ × ℝ :=
  (M.X p.1 p.2, M.S p.1 p.2)

/-- First coordinate of the `m`-th iterate `F^[m]`. -/
def iterX {a b : ℝ} (M : StripMap a b) (m : ℕ) (u s : ℝ) : ℝ :=
  ((stripStep M)^[m] (u, s)).1

/-- Second coordinate of the `m`-th iterate `F^[m]`. -/
def iterS {a b : ℝ} (M : StripMap a b) (m : ℕ) (u s : ℝ) : ℝ :=
  ((stripStep M)^[m] (u, s)).2

lemma stripStep_iter_periodic {a b : ℝ} (M : StripMap a b) :
    ∀ m u s, (stripStep M)^[m] (u + 1, s) =
      (((stripStep M)^[m] (u, s)).1 + 1, ((stripStep M)^[m] (u, s)).2) := by
  intro m
  induction m with
  | zero => intro u s; simp
  | succ m ihm =>
    intro u s
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm u s]
    simp only [stripStep, M.X_periodic, M.S_periodic]

lemma iterX_periodic {a b : ℝ} (M : StripMap a b) (m : ℕ) (u s : ℝ) :
    iterX M m (u + 1) s = iterX M m u s + 1 :=
  congrArg Prod.fst (stripStep_iter_periodic M m u s)

lemma iterS_periodic {a b : ℝ} (M : StripMap a b) (m : ℕ) (u s : ℝ) :
    iterS M m (u + 1) s = iterS M m u s := by
  simpa [iterS] using congrArg Prod.snd (stripStep_iter_periodic M m u s)

lemma stripStep_iter_graph {a b : ℝ} (M : StripMap a b) :
    ∀ m (h : LipGraphSet a b M.L) u,
      (stripStep M)^[m] (u, h.1 u) =
        (iterX M m u (h.1 u), (M.graphTransform^[m] h).1 (iterX M m u (h.1 u))) := by
  intro m
  induction m with
  | zero => intro h u; simp [iterX]
  | succ m ihm =>
    intro h u
    have hstep1 : (stripStep M)^[m + 1] (u, h.1 u) =
        stripStep M ((stripStep M)^[m] (u, h.1 u)) := Function.iterate_succ_apply' _ _ _
    rw [hstep1, ihm h u]
    have hX_eq : iterX M (m + 1) u (h.1 u) =
        M.baseMap (M.graphTransform^[m] h) (iterX M m u (h.1 u)) := by
      unfold iterX StripMap.baseMap
      rw [hstep1, ihm h u]; rfl
    rw [hX_eq, Function.iterate_succ_apply']
    simp only [stripStep, StripMap.baseMap]
    exact Prod.ext rfl (M.graphTransform_apply_baseMap (M.graphTransform^[m] h) _).symm

lemma iterX_succ_graph {a b : ℝ} (M : StripMap a b) (m : ℕ) (h : LipGraphSet a b M.L) (u : ℝ) :
    iterX M (m + 1) u (h.1 u) = M.baseMap (M.graphTransform^[m] h) (iterX M m u (h.1 u)) := by
  unfold iterX StripMap.baseMap
  rw [Function.iterate_succ_apply', stripStep_iter_graph M m h u]; rfl

lemma iterS_graph {a b : ℝ} (M : StripMap a b) (m : ℕ) (h : LipGraphSet a b M.L) (u : ℝ) :
    iterS M m u (h.1 u) = (M.graphTransform^[m] h).1 (iterX M m u (h.1 u)) :=
  congrArg Prod.snd (stripStep_iter_graph M m h u)

lemma iterX_graph_surjective {a b : ℝ} (M : StripMap a b) (m : ℕ) (h : LipGraphSet a b M.L) :
    Function.Surjective (fun u => iterX M m u (h.1 u)) := by
  induction m with
  | zero => intro v; exact ⟨v, rfl⟩
  | succ m ihm =>
    have heq : (fun u => iterX M (m + 1) u (h.1 u)) =
        M.baseMap (M.graphTransform^[m] h) ∘ fun u => iterX M m u (h.1 u) :=
      funext (iterX_succ_graph M m h)
    rw [heq]
    exact (M.baseMap_surjective _).comp ihm

lemma iterX_fixedGraph {a b : ℝ} (M : StripMap a b) :
    ∀ m u, iterX M m u (M.fixedGraph.1 u) = (M.baseMap M.fixedGraph)^[m] u := by
  intro m
  induction m with
  | zero => intro u; rfl
  | succ m ihm =>
    intro u
    rw [iterX_succ_graph M m M.fixedGraph u, ihm u, Function.iterate_succ_apply']
    have hfix : M.graphTransform^[m] M.fixedGraph = M.fixedGraph :=
      Function.IsFixedPt.iterate M.graphTransform_fixedGraph m
    rw [hfix]

/-- For every `m`, there is a smaller open strip `Ioo a_m b_m` containing `Icc a b` on which
`(stripStep M)^[m]` (and hence `iterX M m`, `iterS M m`) is `C^∞`. -/
lemma exists_open_strip_iter {a b a' b' : ℝ} (ha' : a' < a) (hb' : b < b')
    (M : StripMap a b)
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo a' b')) :
    ∀ m : ℕ, ∃ a_m b_m : ℝ, a' ≤ a_m ∧ a_m < a ∧ b < b_m ∧ b_m ≤ b' ∧
      ContDiffOn ℝ ∞ ((stripStep M)^[m]) (Set.univ ×ˢ Ioo a_m b_m) ∧
      (∀ p ∈ Set.univ ×ˢ Ioo a_m b_m, (stripStep M)^[m] p ∈ Set.univ ×ˢ Ioo a' b') := by
  have hF_cd : ContDiffOn ℝ ∞ (stripStep M) (Set.univ ×ˢ Ioo a' b') :=
    hX_cd.prodMk hS_cd
  intro m
  induction m with
  | zero =>
    refine ⟨a', b', le_rfl, ha', hb', le_rfl, ?_, fun _ hp => hp⟩
    simpa using contDiffOn_id (s := Set.univ ×ˢ Ioo a' b')
  | succ m ihm =>
    obtain ⟨a_m, b_m, ha_le, ha_lt, hb_lt, hb_le, hcd_m, hmaps_m⟩ := ihm
    -- W := (univ × Ioo a' b') ∩ (uncurry M.S)⁻¹'(Ioo a_m b_m) is open and contains Icc 0 1 × Icc a b!
    let W : Set (ℝ × ℝ) := (Set.univ ×ˢ Ioo a' b') ∩ (Function.uncurry M.S) ⁻¹' Ioo a_m b_m
    have hW_open : IsOpen W := hS_cd.continuousOn.isOpen_inter_preimage
      ((isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo) isOpen_Ioo
    have hK_sub : Icc (0 : ℝ) 1 ×ˢ Icc a b ⊆ W := by
      intro p hp
      have hS_in := M.S_mem p.1 p.2 hp.2
      exact ⟨⟨trivial, lt_of_lt_of_le ha' hp.2.1, lt_of_le_of_lt hp.2.2 hb'⟩,
        lt_of_lt_of_le ha_lt hS_in.1, lt_of_le_of_lt hS_in.2 hb_lt⟩
    obtain ⟨η, hη_pos, hthick⟩ :=
      (isCompact_Icc.prod isCompact_Icc).exists_thickening_subset_open hW_open hK_sub
    let δ := min (η / 2) (min ((a - a') / 2) ((b' - b) / 2))
    have hδ_pos : 0 < δ := by
      have : 0 < a - a' := sub_pos.mpr ha'
      have : 0 < b' - b := sub_pos.mpr hb'
      positivity
    let a_new := a - δ
    let b_new := b + δ
    have hmaps_step : ∀ p ∈ Set.univ ×ˢ Ioo a_new b_new,
        p ∈ Set.univ ×ˢ Ioo a' b' ∧ stripStep M p ∈ Set.univ ×ˢ Ioo a_m b_m := by
      rintro ⟨u, s⟩ ⟨_, hs_lo, hs_hi⟩
      have hδ_a : δ ≤ (a - a') / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_b : δ ≤ (b' - b) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hδ_η : δ ≤ η / 2 := min_le_left _ _
      have hp_in : (u, s) ∈ Set.univ ×ˢ Ioo a' b' :=
        ⟨trivial, by linarith, by linarith⟩
      -- Shift u into [0, 1] and clamp s into [a, b]
      let n : ℤ := ⌊u⌋
      let u' : ℝ := u - n
      let s' : ℝ := max a (min b s)
      have hu'_mem : u' ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le u), by have := Int.lt_floor_add_one u; linarith⟩
      have hs'_mem : s' ∈ Icc a b :=
        ⟨le_max_left _ _, max_le M.hab (min_le_left _ _)⟩
      have hdist_s : |s - s'| < η := by
        dsimp only [s']
        by_cases hsb : s ≤ b
        · rw [min_eq_right hsb]
          by_cases hsa : a ≤ s
          · rw [max_eq_right hsa, sub_self, abs_zero]; exact hη_pos
          · rw [max_eq_left (le_of_not_ge hsa), abs_sub_comm, abs_of_pos (by linarith)]
            linarith
        · rw [min_eq_left (le_of_not_ge hsb), max_eq_right M.hab, abs_of_pos (by linarith)]
          linarith
      have hmem_thick : (u', s) ∈ Metric.thickening η (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
        rw [Metric.mem_thickening_iff]
        refine ⟨(u', s'), ⟨hu'_mem, hs'_mem⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
        exact hdist_s
      have hW_mem := hthick hmem_thick
      have hS_eq : M.S u s = M.S u' s := by
        have h1 := periodic_add_int (f := fun v => M.S v s) (fun v => M.S_periodic v s) u' n
        dsimp only [u'] at h1
        rwa [sub_add_cancel] at h1
      refine ⟨hp_in, trivial, ?_⟩
      change M.S u s ∈ Ioo a_m b_m
      rw [hS_eq]
      exact hW_mem.2
    have hδ_a : δ ≤ (a - a') / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_b : δ ≤ (b' - b) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨a_new, b_new, by dsimp only [a_new]; linarith, by dsimp only [a_new]; linarith,
      by dsimp only [b_new]; linarith, by dsimp only [b_new]; linarith, ?_, ?_⟩
    · rw [Function.iterate_succ]
      exact hcd_m.comp (hF_cd.mono fun p hp => (hmaps_step p hp).1)
        fun p hp => (hmaps_step p hp).2
    · intro p hp
      rw [Function.iterate_succ_apply]
      exact hmaps_m _ (hmaps_step p hp).2

/-- **Normal Cocycle Bound:**
Along any `C^∞` graph `h ∈ LipGraphSet a b M.L` (when `a < b`), the normal contraction factor
`ν_m(h, u) = ∂_s S_m - (T^[m] h)'(A_m h u) * ∂_s X_m` satisfies `|ν_m(h, u)| ≤ q ^ m`. -/
lemma normal_cocycle_bound {a b a' b' : ℝ} (ha' : a' < a) (hab : a < b) (hb' : b < b')
    (M : StripMap a b)
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo a' b')) :
    ∀ m : ℕ, ∀ (h : LipGraphSet a b M.L), ContDiff ℝ ∞ h.1 → ∀ u : ℝ,
      |pderivS (Function.uncurry (iterS M m)) (u, h.1 u) -
        deriv (M.graphTransform^[m] h).1 (iterX M m u (h.1 u)) *
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u)| ≤
        (M.contrRate : ℝ) ^ m := by
  have hU_open : IsOpen (Set.univ ×ˢ Ioo a' b') := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  intro m
  induction m with
  | zero =>
    intro h _ u
    have hS0 : pderivS (Function.uncurry (iterS M 0)) (u, h.1 u) = 1 := by
      change deriv (fun s : ℝ => s) (h.1 u) = 1; simp
    have hX0 : pderivS (Function.uncurry (iterX M 0)) (u, h.1 u) = 0 := by
      change deriv (fun _ : ℝ => u) (h.1 u) = 0; simp
    rw [hS0, hX0]; simp
  | succ m ihm =>
    intro h hh_cd u
    obtain ⟨a_m, b_m, _, ha_m, hb_m, _, hFm_cd, _⟩ := exists_open_strip_iter ha' hb' M hX_cd hS_cd m
    have hUm_open : IsOpen (Set.univ ×ˢ Ioo a_m b_m) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
    have hXm_cd : ContDiffOn ℝ ∞ (Function.uncurry (iterX M m)) (Set.univ ×ˢ Ioo a_m b_m) :=
      (contDiffOn_fst (s := Set.univ)).comp hFm_cd fun _ _ => trivial
    have hSm_cd : ContDiffOn ℝ ∞ (Function.uncurry (iterS M m)) (Set.univ ×ˢ Ioo a_m b_m) :=
      (contDiffOn_snd (s := Set.univ)).comp hFm_cd fun _ _ => trivial
    have hiter_cd : ∀ r, ContDiff ℝ ∞ (M.graphTransform^[r] h).1 := by
      intro r
      induction r with
      | zero => simpa using hh_cd
      | succ r ihr =>
        rw [Function.iterate_succ_apply']
        exact (contDiff_graphTransform ha' hb' M hX_cd hS_cd _ ihr).2.2.2
    set h_m := M.graphTransform^[m] h
    set h_m1 := M.graphTransform h_m
    set u_m := iterX M m u (h.1 u)
    set u_m1 := M.baseMap h_m u_m
    have hhm_cd : ContDiff ℝ ∞ h_m.1 := hiter_cd m
    have hhm1_cd : ContDiff ℝ ∞ h_m1.1 := by
      simpa only [h_m1, h_m, ← Function.iterate_succ_apply'] using hiter_cd (m + 1)
    have hp_in_m : (u, h.1 u) ∈ Set.univ ×ˢ Ioo a_m b_m :=
      ⟨trivial, lt_of_lt_of_le ha_m (h.2.2.1 u).1, lt_of_le_of_lt (h.2.2.1 u).2 hb_m⟩
    have hpm_in : (u_m, h_m.1 u_m) ∈ Set.univ ×ˢ Ioo a' b' :=
      ⟨trivial, lt_of_lt_of_le ha' (h_m.2.2.1 u_m).1, lt_of_le_of_lt (h_m.2.2.1 u_m).2 hb'⟩
    have hF_m_val : (iterX M m u (h.1 u), iterS M m u (h.1 u)) = (u_m, h_m.1 u_m) :=
      Prod.ext rfl (iterS_graph M m h u)
    -- Chain rule for ∂_s of iterX (m + 1) and iterS (m + 1) at (u, h u)!
    have hd_Xm : HasDerivAt (fun s => iterX M m u s)
        (pderivS (Function.uncurry (iterX M m)) (u, h.1 u)) (h.1 u) :=
      hasDerivAt_pderivS ((hXm_cd.contDiffAt (hUm_open.mem_nhds hp_in_m)).differentiableAt (by simp))
    have hd_Sm : HasDerivAt (fun s => iterS M m u s)
        (pderivS (Function.uncurry (iterS M m)) (u, h.1 u)) (h.1 u) :=
      hasDerivAt_pderivS ((hSm_cd.contDiffAt (hUm_open.mem_nhds hp_in_m)).differentiableAt (by simp))
    have hpair_d : HasDerivAt (fun s => (iterX M m u s, iterS M m u s))
        (pderivS (Function.uncurry (iterX M m)) (u, h.1 u),
          pderivS (Function.uncurry (iterS M m)) (u, h.1 u)) (h.1 u) :=
      hd_Xm.prodMk hd_Sm
    have hX_diff : DifferentiableAt ℝ (Function.uncurry M.X) (u_m, h_m.1 u_m) :=
      (hX_cd.contDiffAt (hU_open.mem_nhds hpm_in)).differentiableAt (by simp)
    have hS_diff : DifferentiableAt ℝ (Function.uncurry M.S) (u_m, h_m.1 u_m) :=
      (hS_cd.contDiffAt (hU_open.mem_nhds hpm_in)).differentiableAt (by simp)
    have hpX_m1 : pderivS (Function.uncurry (iterX M (m + 1))) (u, h.1 u) =
        pderivU (Function.uncurry M.X) (u_m, h_m.1 u_m) *
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u) +
        pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m) *
          pderivS (Function.uncurry (iterS M m)) (u, h.1 u) := by
      have heq : (fun s => iterX M (m + 1) u s) =
          Function.uncurry M.X ∘ fun s => (iterX M m u s, iterS M m u s) := by
        ext s; unfold iterX; rw [Function.iterate_succ_apply']; rfl
      change deriv (fun s => iterX M (m + 1) u s) (h.1 u) = _
      rw [heq]
      have hcomp := (hF_m_val ▸ hX_diff.hasFDerivAt).comp_hasDerivAt (h.1 u) hpair_d
      rw [hcomp.deriv]
      have hvec : (pderivS (Function.uncurry (iterX M m)) (u, h.1 u),
            pderivS (Function.uncurry (iterS M m)) (u, h.1 u)) =
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u) • ((1 : ℝ), (0 : ℝ)) +
          pderivS (Function.uncurry (iterS M m)) (u, h.1 u) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hF_m_val, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← pderivU_eq_fderiv hX_diff, ← pderivS_eq_fderiv hX_diff]
      ring
    have hpS_m1 : pderivS (Function.uncurry (iterS M (m + 1))) (u, h.1 u) =
        pderivU (Function.uncurry M.S) (u_m, h_m.1 u_m) *
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u) +
        pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m) *
          pderivS (Function.uncurry (iterS M m)) (u, h.1 u) := by
      have heq : (fun s => iterS M (m + 1) u s) =
          Function.uncurry M.S ∘ fun s => (iterX M m u s, iterS M m u s) := by
        ext s; unfold iterS; rw [Function.iterate_succ_apply']; rfl
      change deriv (fun s => iterS M (m + 1) u s) (h.1 u) = _
      rw [heq]
      have hcomp := (hF_m_val ▸ hS_diff.hasFDerivAt).comp_hasDerivAt (h.1 u) hpair_d
      rw [hcomp.deriv]
      have hvec : (pderivS (Function.uncurry (iterX M m)) (u, h.1 u),
            pderivS (Function.uncurry (iterS M m)) (u, h.1 u)) =
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u) • ((1 : ℝ), (0 : ℝ)) +
          pderivS (Function.uncurry (iterS M m)) (u, h.1 u) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hF_m_val, hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← pderivU_eq_fderiv hS_diff, ← pderivS_eq_fderiv hS_diff]
      ring
    -- Differentiate h_m1 (M.X v (h_m v)) = M.S v (h_m v) at v = u_m!
    have hgraph_d :
        deriv h_m1.1 u_m1 * (pderivU (Function.uncurry M.X) (u_m, h_m.1 u_m) +
          pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m) * deriv h_m.1 u_m) =
        pderivU (Function.uncurry M.S) (u_m, h_m.1 u_m) +
          pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m) * deriv h_m.1 u_m := by
      have heq : (fun v => h_m1.1 (M.baseMap h_m v)) = fun v => M.S v (h_m.1 v) :=
        funext fun v => M.graphTransform_apply_baseMap h_m v
      have hA_d : HasDerivAt (M.baseMap h_m)
          (pderivU (Function.uncurry M.X) (u_m, h_m.1 u_m) +
            pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m) * deriv h_m.1 u_m) u_m :=
        hasDerivAt_comp_graph hX_diff ((hhm_cd.differentiable (by simp) u_m).hasDerivAt)
      have hlhs := ((hhm1_cd.differentiable (by simp) u_m1).hasDerivAt).comp u_m hA_d
      have hrhs : HasDerivAt (fun v => M.S v (h_m.1 v))
          (pderivU (Function.uncurry M.S) (u_m, h_m.1 u_m) +
            pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m) * deriv h_m.1 u_m) u_m :=
        hasDerivAt_comp_graph hS_diff ((hhm_cd.differentiable (by simp) u_m).hasDerivAt)
      rw [← heq] at hrhs
      exact hlhs.unique hrhs
    -- Multiplicative cocycle identity!
    have hcocycle :
        pderivS (Function.uncurry (iterS M (m + 1))) (u, h.1 u) -
          deriv (M.graphTransform^[m + 1] h).1 (iterX M (m + 1) u (h.1 u)) *
            pderivS (Function.uncurry (iterX M (m + 1))) (u, h.1 u) =
        (pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m) -
          deriv h_m1.1 u_m1 * pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m)) *
        (pderivS (Function.uncurry (iterS M m)) (u, h.1 u) -
          deriv h_m.1 u_m * pderivS (Function.uncurry (iterX M m)) (u, h.1 u)) := by
      have h1 : M.graphTransform^[m + 1] h = h_m1 := Function.iterate_succ_apply' _ _ _
      have h2 : iterX M (m + 1) u (h.1 u) = u_m1 := iterX_succ_graph M m h u
      rw [h1, h2, hpS_m1, hpX_m1]
      linear_combination -hgraph_d * pderivS (Function.uncurry (iterX M m)) (u, h.1 u)
    rw [hcocycle, abs_mul, pow_succ']
    have hstep_q : |pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m) -
        deriv h_m1.1 u_m1 * pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m)| ≤ (M.contrRate : ℝ) := by
      have hSs : |pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m)| ≤ M.κ :=
        abs_pderivS_le_of_lip ha' hab hb' hS_cd M.S_s_lip u_m (h_m.2.2.1 u_m)
      have hXs : |pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m)| ≤ M.C_X :=
        abs_pderivS_le_of_lip ha' hab hb' hX_cd M.X_s_lip u_m (h_m.2.2.1 u_m)
      have hdL : |deriv h_m1.1 u_m1| ≤ M.L :=
        abs_deriv_le_of_lip (hhm1_cd.differentiable (by simp)) h_m1.2.2.2 u_m1
      have htri := abs_sub (pderivS (Function.uncurry M.S) (u_m, h_m.1 u_m))
        (deriv h_m1.1 u_m1 * pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m))
      have hmul : |deriv h_m1.1 u_m1 * pderivS (Function.uncurry M.X) (u_m, h_m.1 u_m)| ≤ M.L * M.C_X := by
        rw [abs_mul]; exact mul_le_mul hdL hXs (abs_nonneg _) M.hL
      change _ ≤ M.κ + M.C_X * M.L
      linarith
    exact mul_le_mul hstep_q (ihm h hh_cd u) (abs_nonneg _) M.contrRate.2

/-- Uniform positive lower bound on `deriv (A^[m])` when `A` is `C^1`-conjugate to translation
via a `C^1` degree-1 diffeomorphism `H`. -/
lemma deriv_iterate_lower_of_C1_conj {A H : ℝ → ℝ} {α : ℝ}
    (hA_cd : ContDiff ℝ 1 A) (hH_cd : ContDiff ℝ 1 H)
    (hH_per : ∀ u, H (u + 1) = H u + 1)
    (hH_pos : ∀ u, 0 < deriv H u)
    (hconj : ∀ u, A (H u) = H (u + α)) :
    ∃ c_min > 0, ∀ m : ℕ, ∀ v : ℝ, c_min ≤ deriv (A^[m]) v := by
  have hH_cont : Continuous (deriv H) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp (by simpa using hH_cd)).2.2.continuous
  have hH_dper : ∀ u, deriv H (u + 1) = deriv H u := fun u => by
    have h1 : deriv (fun v => H (v + 1)) u = deriv H (u + 1) := deriv_comp_add_const H 1 u
    have heq : (fun v => H (v + 1)) = fun v => H v + 1 := funext hH_per
    rw [← h1, heq, deriv_add_const]
  -- Compact min & max of deriv H on [0, 1]
  obtain ⟨x_min, _, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hH_cont.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hH_cont.continuousOn
  let m_H := deriv H x_min
  let M_H := deriv H x_max
  have hm_pos : 0 < m_H := hH_pos x_min
  have hM_pos : 0 < M_H := hH_pos x_max
  have hderiv_bounds : ∀ u, m_H ≤ deriv H u ∧ deriv H u ≤ M_H := by
    intro u
    let n : ℤ := ⌊u⌋
    have hmem : u - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le u), by
      have := Int.lt_floor_add_one u; linarith⟩
    have heq : deriv H u = deriv H (u - n) := by
      have h1 := periodic_add_int hH_dper (u - n) n
      rwa [sub_add_cancel] at h1
    rw [heq]
    exact ⟨hmin hmem, hmax hmem⟩
  -- H is surjective (degree-1 + continuous)
  have hH_add_int : ∀ (n : ℤ) (u : ℝ), H (u + n) = H u + n := by
    intro n
    induction n using Int.induction_on with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      have ihu := ih u
      push_cast at ihu ⊢
      rw [← add_assoc, hH_per, ihu]; ring
    | pred n ih =>
      intro u
      have ihu := ih u
      push_cast at ihu ⊢
      have h1 := hH_per (u - ↑n - 1)
      have h2 : u - ↑n - 1 + 1 = u - ↑n := by ring
      rw [h2] at h1
      have h3 : u + (-↑n - 1) = u - ↑n - 1 := by ring
      have h5 : u + -(n : ℝ) = u - n := by ring
      rw [h5] at ihu
      rw [h3]; linarith
  have hH_surj : Function.Surjective H := by
    intro y
    let n : ℤ := ⌊y - H 0⌋
    have hlo : H (n : ℝ) ≤ y := by
      have h1 := hH_add_int n 0
      rw [zero_add] at h1
      rw [h1]; linarith [Int.floor_le (y - H 0)]
    have hhi : y ≤ H ((n + 1 : ℤ) : ℝ) := by
      have h1 := hH_add_int (n + 1) 0
      rw [zero_add] at h1
      rw [h1]; push_cast; linarith [Int.lt_floor_add_one (y - H 0)]
    have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by push_cast; linarith
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hle hH_cd.continuous.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  -- A^[m] (H u) = H (u + m * α)
  have hconj_iter : ∀ m : ℕ, ∀ u : ℝ, A^[m] (H u) = H (u + m * α) := by
    intro m
    induction m with
    | zero => intro u; simp
    | succ m ihm =>
      intro u
      rw [Function.iterate_succ_apply', ihm u, hconj, Nat.cast_add, Nat.cast_one]
      congr 1; ring
  have hA_iter_cd : ∀ m : ℕ, ContDiff ℝ 1 (A^[m]) := by
    intro m
    induction m with
    | zero => exact contDiff_id
    | succ m ihm =>
      rw [Function.iterate_succ']
      exact hA_cd.comp ihm
  refine ⟨m_H / M_H, div_pos hm_pos hM_pos, fun m v => ?_⟩
  obtain ⟨u, rfl⟩ := hH_surj v
  have hcomp_d : HasDerivAt (fun w => A^[m] (H w)) (deriv (A^[m]) (H u) * deriv H u) u :=
    ((hA_iter_cd m).differentiable one_ne_zero (H u)).hasDerivAt.comp u
      (hH_cd.differentiable one_ne_zero u).hasDerivAt
  have hrhs_d : HasDerivAt (fun w => H (w + m * α)) (deriv H (u + m * α)) u := by
    have h1 := (hH_cd.differentiable one_ne_zero (u + m * α)).hasDerivAt.comp u
      ((hasDerivAt_id u).add_const (m * α))
    simpa [Function.comp_def] using h1
  have heq : (fun w => A^[m] (H w)) = fun w => H (w + m * α) := funext (hconj_iter m)
  rw [heq] at hcomp_d
  have hmul_eq : deriv (A^[m]) (H u) * deriv H u = deriv H (u + m * α) := hcomp_d.unique hrhs_d
  have hd_eq : deriv (A^[m]) (H u) = deriv H (u + m * α) / deriv H u :=
    eq_div_of_mul_eq (ne_of_gt (hH_pos u)) hmul_eq
  rw [hd_eq]
  have ⟨h1, _⟩ := hderiv_bounds (u + m * α)
  have ⟨_, h2⟩ := hderiv_bounds u
  calc m_H / M_H ≤ deriv H (u + m * α) / M_H := div_le_div_of_nonneg_right h1 hM_pos.le
    _ ≤ deriv H (u + m * α) / deriv H u :=
        div_le_div_of_nonneg_left (hH_pos _).le (hH_pos u) h2

/-- **`m`-th Iterate `C^∞` Upgrade (`fixedGraph_contDiff_infty_of_C1_conj`):**
Following §4 "Smoothness and the original clock": if `X, S` are `C^∞` on an open strip
`ℝ × Ioo a' b'` containing `ℝ × Icc a b`, `M.fixedGraph.1` is `C^1`, `deriv (M.graphTransform^[n] h₀).1`
converges uniformly to `deriv M.fixedGraph.1` for some `C^∞` `h₀`, and the induced circle lift
`A_* u := M.X u (M.fixedGraph.1 u)` is `C^1`-conjugate to translation `u ↦ u + α` via a `C^1`
degree-1 diffeomorphism `H`, then **`ContDiff ℝ ∞ M.fixedGraph.1`**! -/
theorem fixedGraph_contDiff_infty_of_C1_conj {a b a' b' : ℝ} (ha' : a' < a) (hb' : b < b')
    (M : StripMap a b)
    (hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b'))
    (hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo a' b'))
    (hfix_C1 : ContDiff ℝ 1 M.fixedGraph.1)
    (h₀ : LipGraphSet a b M.L) (hh₀_cd : ContDiff ℝ ∞ h₀.1)
    (hderiv_unif : TendstoUniformly (fun n => deriv (M.graphTransform^[n] h₀).1)
      (deriv M.fixedGraph.1) atTop)
    {H : ℝ → ℝ} {α : ℝ}
    (hH_cd : ContDiff ℝ 1 H)
    (hH_per : ∀ u, H (u + 1) = H u + 1)
    (hH_pos : ∀ u, 0 < deriv H u)
    (hconj : ∀ u, M.X (H u) (M.fixedGraph.1 (H u)) = H (u + α)) :
    ContDiff ℝ ∞ M.fixedGraph.1 := by
  -- Degenerate case a = b: fixedGraph is constant!
  rcases eq_or_lt_of_le M.hab with rfl | hab_lt
  · have hconst : (M.fixedGraph.1 : ℝ → ℝ) = fun _ => a := funext fun u => by
      have ⟨h1, h2⟩ := M.fixedGraph.2.2.1 u; linarith
    rw [hconst]; exact contDiff_const
  -- Non-degenerate case a < b
  have hAstar_cd : ContDiff ℝ 1 (M.baseMap M.fixedGraph) := by
    have hpair : ContDiff ℝ 1 (fun u => (u, M.fixedGraph.1 u)) := contDiff_id.prodMk hfix_C1
    have hX1 : ContDiffOn ℝ 1 (Function.uncurry M.X) (Set.univ ×ˢ Ioo a' b') :=
      hX_cd.of_le (by simp)
    exact contDiffOn_univ.mp (hX1.comp hpair.contDiffOn fun u _ =>
      ⟨trivial, lt_of_lt_of_le ha' (M.fixedGraph.2.2.1 u).1,
        lt_of_le_of_lt (M.fixedGraph.2.2.1 u).2 hb'⟩)
  obtain ⟨c_min, hc_min_pos, hc_min_bd⟩ := deriv_iterate_lower_of_C1_conj hAstar_cd hH_cd
    hH_per hH_pos hconj
  have hiter_cd : ∀ n, ContDiff ℝ ∞ (M.graphTransform^[n] h₀).1 := by
    intro n
    induction n with
    | zero => simpa using hh₀_cd
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact (contDiff_graphTransform ha' hb' M hX_cd hS_cd _ ihn).2.2.2
  have hunif0 : TendstoUniformly (fun n => (M.graphTransform^[n] h₀).1) M.fixedGraph.1 atTop :=
    tendstoUniformly_iterate_fixedGraph M h₀
  -- Prove ContDiff ℝ j M.fixedGraph.1 for every j : ℕ!
  rw [contDiff_infty]
  intro j
  let c₀ : ℝ := min (c_min / 2) 1
  have hc₀_pos : 0 < c₀ := lt_min (by linarith) zero_lt_one
  have hc₀_le1 : c₀ ≤ 1 := min_le_right _ _
  -- Choose m ≥ 1 so that q^m ≤ (1/2) * c₀^(j + 1)!
  have htend_q : Tendsto (fun m : ℕ => (M.contrRate : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one M.contrRate.2 M.hq_lt1
  have hev_m : ∀ᶠ m : ℕ in atTop, (M.contrRate : ℝ) ^ m < (1 / 2) * c₀ ^ (j + 1) :=
    htend_q.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨N_m, hNm⟩ := Filter.eventually_atTop.mp hev_m
  let m : ℕ := max N_m 1
  have hm_ge1 : 1 ≤ m := le_max_right _ _
  have hqm_le : (M.contrRate : ℝ) ^ m ≤ (1 / 2) * c₀ ^ (j + 1) := (hNm m (le_max_left _ _)).le
  -- Open strip and partial derivative bounds for the m-th iterate (iterX M m, iterS M m)
  obtain ⟨a_m, b_m, _, ha_m, hb_m, _, hFm_cd, _⟩ := exists_open_strip_iter ha' hb' M hX_cd hS_cd m
  have hUm_open : IsOpen (Set.univ ×ˢ Ioo a_m b_m) := (isOpen_univ : IsOpen (Set.univ : Set ℝ)).prod isOpen_Ioo
  have hXm_cd : ContDiffOn ℝ ∞ (Function.uncurry (iterX M m)) (Set.univ ×ˢ Ioo a_m b_m) :=
    (contDiffOn_fst (s := Set.univ)).comp hFm_cd fun _ _ => trivial
  have hSm_cd : ContDiffOn ℝ ∞ (Function.uncurry (iterS M m)) (Set.univ ×ˢ Ioo a_m b_m) :=
    (contDiffOn_snd (s := Set.univ)).comp hFm_cd fun _ _ => trivial
  obtain ⟨B_X, hBX_nn, hBX_bd⟩ := exists_bound_iterPDeriv_strip ha_m M.hab hb_m hXm_cd
    (Or.inr (iterX_periodic M m)) (max (j + 1) 2)
  obtain ⟨B_S, hBS_nn, hBS_bd⟩ := exists_bound_iterPDeriv_strip ha_m M.hab hb_m hSm_cd
    (Or.inl (iterS_periodic M m)) (j + 1)
  let B_map : ℝ := max B_X B_S
  -- Find n₀ such that for all n ≥ n₀ and u : ℝ, deriv (iterX M m · (h_n ·)) u ≥ c_min / 2 ≥ c₀!
  let L_sens : ℝ := B_X * (1 + M.L) + B_X + 1
  have hL_sens_pos : 0 < L_sens := by have := M.hL; positivity
  let ε : ℝ := (c_min / 2) / L_sens
  have hε_pos : 0 < ε := div_pos (by linarith) hL_sens_pos
  rw [Metric.tendstoUniformly_iff] at hunif0 hderiv_unif
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hunif0 ε hε_pos)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hderiv_unif ε hε_pos)
  let n₀ : ℕ := max N₀ N₁
  have hAm_deriv_ge : ∀ n ≥ n₀, ∀ u : ℝ,
      c₀ ≤ deriv (fun v => iterX M m v ((M.graphTransform^[n] h₀).1 v)) u := by
    intro n hn u
    set h := M.graphTransform^[n] h₀
    have hh_mem : h.1 u ∈ Icc a b := h.2.2.1 u
    have hfix_mem : M.fixedGraph.1 u ∈ Icc a b := M.fixedGraph.2.2.1 u
    have hd_hn : deriv (fun v => iterX M m v (h.1 v)) u =
        pderivU (Function.uncurry (iterX M m)) (u, h.1 u) +
          pderivS (Function.uncurry (iterX M m)) (u, h.1 u) * deriv h.1 u :=
      (hasDerivAt_comp_graph
        ((hXm_cd.contDiffAt (hUm_open.mem_nhds ⟨trivial, lt_of_lt_of_le ha_m hh_mem.1,
          lt_of_le_of_lt hh_mem.2 hb_m⟩)).differentiableAt (by simp))
        (((hiter_cd n).differentiable (by simp) u).hasDerivAt)).deriv
    have hd_fix : deriv ((M.baseMap M.fixedGraph)^[m]) u =
        pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) +
          pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) * deriv M.fixedGraph.1 u := by
      have heq : (M.baseMap M.fixedGraph)^[m] = fun v => iterX M m v (M.fixedGraph.1 v) :=
        funext fun v => (iterX_fixedGraph M m v).symm
      rw [heq]
      exact (hasDerivAt_comp_graph
        ((hXm_cd.contDiffAt (hUm_open.mem_nhds ⟨trivial, lt_of_lt_of_le ha_m hfix_mem.1,
          lt_of_le_of_lt hfix_mem.2 hb_m⟩)).differentiableAt (by simp))
        ((hfix_C1.differentiable one_ne_zero u).hasDerivAt)).deriv
    -- MVT in s for pderivU and pderivS of iterX M m
    have hmvt_s : ∀ (ψ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ ψ (Set.univ ×ˢ Ioo a_m b_m) →
        (∀ s ∈ Icc a b, |pderivS ψ (u, s)| ≤ B_X) →
        |ψ (u, h.1 u) - ψ (u, M.fixedGraph.1 u)| ≤ B_X * |h.1 u - M.fixedGraph.1 u| := by
      intro ψ hψ hψ_bd
      have hψ_s_diff : ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun t => ψ (u, t)) s := fun s hs => by
        have h1 := ((hψ.contDiffAt (x := (u, s)) (hUm_open.mem_nhds ⟨trivial, lt_of_lt_of_le ha_m hs.1,
          lt_of_le_of_lt hs.2 hb_m⟩)).differentiableAt (by simp)).hasFDerivAt
        have h2 : HasDerivAt (fun t : ℝ => (u, t)) (0, 1) s :=
          (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
        exact (h1.comp_hasDerivAt s h2).differentiableAt
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => ψ (u, t))
        (fun s hs => hψ_s_diff s hs) (fun s hs => by simpa [Real.norm_eq_abs, pderivS] using hψ_bd s hs)
        (convex_Icc a b) hfix_mem hh_mem
      simpa [Real.norm_eq_abs] using hmvt
    have hdiff_U : |pderivU (Function.uncurry (iterX M m)) (u, h.1 u) -
        pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)| ≤
        B_X * |h.1 u - M.fixedGraph.1 u| :=
      hmvt_s (pderivU (Function.uncurry (iterX M m))) (contDiffOn_pderivU hUm_open hXm_cd)
        fun s hs => by
          change |pderivS (iterPDeriv 1 0 (Function.uncurry (iterX M m))) (u, s)| ≤ B_X
          rw [pderivS_iterPDeriv_eq hUm_open hXm_cd 1 0
            ⟨trivial, lt_of_lt_of_le ha_m hs.1, lt_of_le_of_lt hs.2 hb_m⟩]
          exact hBX_bd 1 1 (by omega) (by omega) u s hs
    have hdiff_S : |pderivS (Function.uncurry (iterX M m)) (u, h.1 u) -
        pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)| ≤
        B_X * |h.1 u - M.fixedGraph.1 u| :=
      hmvt_s (pderivS (Function.uncurry (iterX M m))) (contDiffOn_pderivS hUm_open hXm_cd)
        fun s hs => hBX_bd 0 2 (by omega) (by omega) u s hs
    have hS_bd_u : |pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)| ≤ B_X :=
      hBX_bd 0 1 (by omega) (by omega) u (M.fixedGraph.1 u) hfix_mem
    have hdh_L : |deriv h.1 u| ≤ M.L :=
      abs_deriv_le_of_lip ((hiter_cd n).differentiable (by simp)) h.2.2.2 u
    have he0 : |h.1 u - M.fixedGraph.1 u| < ε := by
      have := hN₀ n (le_trans (le_max_left _ _) hn) u
      rwa [Real.dist_eq, abs_sub_comm] at this
    have he1 : |deriv h.1 u - deriv M.fixedGraph.1 u| < ε := by
      have := hN₁ n (le_trans (le_max_right _ _) hn) u
      rwa [Real.dist_eq, abs_sub_comm] at this
    have hdiff_tot : |deriv (fun v => iterX M m v (h.1 v)) u -
        deriv ((M.baseMap M.fixedGraph)^[m]) u| ≤ c_min / 2 := by
      rw [hd_hn, hd_fix]
      have hsplit : pderivU (Function.uncurry (iterX M m)) (u, h.1 u) +
            pderivS (Function.uncurry (iterX M m)) (u, h.1 u) * deriv h.1 u -
            (pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) +
              pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) * deriv M.fixedGraph.1 u) =
          (pderivU (Function.uncurry (iterX M m)) (u, h.1 u) -
            pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) +
          (pderivS (Function.uncurry (iterX M m)) (u, h.1 u) -
            pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) * deriv h.1 u +
          pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) *
            (deriv h.1 u - deriv M.fixedGraph.1 u) := by ring
      rw [hsplit]
      have ht1 := abs_add_le
        ((pderivU (Function.uncurry (iterX M m)) (u, h.1 u) -
          pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) +
         (pderivS (Function.uncurry (iterX M m)) (u, h.1 u) -
          pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) * deriv h.1 u)
        (pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) *
          (deriv h.1 u - deriv M.fixedGraph.1 u))
      have ht2 := abs_add_le
        (pderivU (Function.uncurry (iterX M m)) (u, h.1 u) -
          pderivU (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u))
        ((pderivS (Function.uncurry (iterX M m)) (u, h.1 u) -
          pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) * deriv h.1 u)
      have hm1 : |(pderivS (Function.uncurry (iterX M m)) (u, h.1 u) -
          pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u)) * deriv h.1 u| ≤
          B_X * M.L * ε := by
        rw [abs_mul]
        calc _ ≤ (B_X * |h.1 u - M.fixedGraph.1 u|) * M.L :=
              mul_le_mul hdiff_S hdh_L (abs_nonneg _) (by positivity)
          _ ≤ (B_X * ε) * M.L :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he0.le hBX_nn) M.hL
          _ = B_X * M.L * ε := by ring
      have hm2 : |pderivS (Function.uncurry (iterX M m)) (u, M.fixedGraph.1 u) *
          (deriv h.1 u - deriv M.fixedGraph.1 u)| ≤ B_X * ε := by
        rw [abs_mul]
        exact mul_le_mul hS_bd_u he1.le (abs_nonneg _) hBX_nn
      have hU_e : B_X * |h.1 u - M.fixedGraph.1 u| ≤ B_X * ε :=
        mul_le_mul_of_nonneg_left he0.le hBX_nn
      have hLε : L_sens * ε = c_min / 2 := mul_div_cancel₀ _ (ne_of_gt hL_sens_pos)
      dsimp only [L_sens] at hLε
      nlinarith only [ht1, ht2, hdiff_U, hU_e, hm1, hm2, hLε, hε_pos]
    have hge_half : c_min / 2 ≤ deriv (fun v => iterX M m v (h.1 v)) u := by
      have := (abs_le.mp hdiff_tot).1
      linarith [hc_min_bd m u]
    exact (min_le_left _ _).trans hge_half
  -- Apply `contDiff_nat_of_graph_iterates` to the subsequence `g_r := M.graphTransform^[n₀ + r * m] h₀`!
  let idx : ℕ → ℕ := fun r => n₀ + r * m
  have hidx_tend : Tendsto idx atTop atTop :=
    tendsto_atTop_mono (fun r => by
      dsimp only [idx]
      exact le_trans (Nat.le_mul_of_pos_right r hm_ge1) (Nat.le_add_left _ _)) tendsto_id
  have hstep_sub : ∀ r u,
      (M.graphTransform^[idx (r + 1)] h₀).1 (iterX M m u ((M.graphTransform^[idx r] h₀).1 u)) =
      iterS M m u ((M.graphTransform^[idx r] h₀).1 u) := by
    intro r u
    have hiter_eq : M.graphTransform^[idx (r + 1)] h₀ = M.graphTransform^[m] (M.graphTransform^[idx r] h₀) := by
      rw [show idx (r + 1) = m + idx r by dsimp only [idx]; ring, Function.iterate_add_apply]
    rw [hiter_eq]
    exact (iterS_graph M m (M.graphTransform^[idx r] h₀) u).symm
  have hcontr_sub : ∀ k, 2 ≤ k → k ≤ j + 1 → ∃ q_k < 1, ∀ r u,
      |(pderivS (Function.uncurry (iterS M m)) (u, (M.graphTransform^[idx r] h₀).1 u) -
          deriv (M.graphTransform^[idx (r + 1)] h₀).1
            (iterX M m u ((M.graphTransform^[idx r] h₀).1 u)) *
          pderivS (Function.uncurry (iterX M m)) (u, (M.graphTransform^[idx r] h₀).1 u)) /
        deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u ^ k| ≤ q_k := by
    intro k _ hkj
    refine ⟨1 / 2, by norm_num, fun r u => ?_⟩
    have hiter_eq : M.graphTransform^[idx (r + 1)] h₀ = M.graphTransform^[m] (M.graphTransform^[idx r] h₀) := by
      rw [show idx (r + 1) = m + idx r by dsimp only [idx]; ring, Function.iterate_add_apply]
    rw [hiter_eq]
    have hnum := normal_cocycle_bound ha' hab_lt hb' M hX_cd hS_cd m
      (M.graphTransform^[idx r] h₀) (hiter_cd (idx r)) u
    have hden_ge : c₀ ≤ deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u :=
      hAm_deriv_ge (idx r) (Nat.le_add_right _ _) u
    have hden_pos : 0 < deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u :=
      lt_of_lt_of_le hc₀_pos hden_ge
    have hpow_ge : c₀ ^ (j + 1) ≤
        deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u ^ k := by
      calc c₀ ^ (j + 1) ≤ c₀ ^ k := pow_le_pow_of_le_one hc₀_pos.le hc₀_le1 hkj
        _ ≤ deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u ^ k :=
            pow_le_pow_left₀ hc₀_pos.le hden_ge k
    rw [abs_div, abs_of_pos (pow_pos hden_pos k)]
    calc _ ≤ (M.contrRate : ℝ) ^ m / deriv (fun v => iterX M m v ((M.graphTransform^[idx r] h₀).1 v)) u ^ k :=
          div_le_div_of_nonneg_right hnum (pow_pos hden_pos k).le
      _ ≤ (M.contrRate : ℝ) ^ m / c₀ ^ (j + 1) :=
          div_le_div_of_nonneg_left (pow_nonneg M.contrRate.2 m) (pow_pos hc₀_pos _) hpow_ge
      _ ≤ 1 / 2 := (div_le_iff₀ (pow_pos hc₀_pos _)).mpr hqm_le
  have htend_sub : TendstoUniformly (fun r => (M.graphTransform^[idx r] h₀).1) M.fixedGraph.1 atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε' hε'
    have h0 := Metric.tendstoUniformly_iff.mp (tendstoUniformly_iterate_fixedGraph M h₀) ε' hε'
    exact hidx_tend.eventually h0
  exact (contDiff_nat_of_graph_iterates (j := j) ha_m hb_m M.hL hc₀_pos
    (le_trans hBX_nn (le_max_left _ _)) hXm_cd hSm_cd
    (fun p q h1 h2 u s hs => (hBX_bd p q h1 (le_trans h2 (le_max_left _ _)) u s hs).trans (le_max_left _ _))
    (fun p q h1 h2 u s hs => (hBS_bd p q h1 h2 u s hs).trans (le_max_right _ _))
    (fun r => hiter_cd (idx r))
    (fun r u => (M.graphTransform^[idx r] h₀).2.1 u)
    (fun r u => (M.graphTransform^[idx r] h₀).2.2.1 u)
    (fun r u => abs_deriv_le_of_lip ((hiter_cd (idx r)).differentiable (by simp))
      (M.graphTransform^[idx r] h₀).2.2.2 u)
    (fun r => iterX_graph_surjective M m (M.graphTransform^[idx r] h₀))
    (fun r u => hAm_deriv_ge (idx r) (Nat.le_add_right _ _) u)
    hstep_sub hcontr_sub htend_sub).1

end AttractingTori.Proofs.GraphTransformUpgrade
