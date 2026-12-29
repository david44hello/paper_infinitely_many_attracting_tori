-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs

open scoped ContDiff
open AttractingTori

/-- A `C^∞` embedded torus is in particular a `C^1` embedded torus with the same carrier
and tangent spaces. -/
def torusToC1 {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus ∞ d n M) : EmbeddedTorus 1 d n M where
  param := T.param
  smooth := T.smooth.of_le (by simp)
  periodic := T.periodic
  injModZ := T.injModZ
  immersion := T.immersion
  subset_ambient := T.subset_ambient

@[simp]
lemma torusToC1_carrier {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus ∞ d n M) : (torusToC1 T).carrier = T.carrier := rfl

lemma isAbsJNormallyAttracting_toC1 {d n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} {T : EmbeddedTorus ∞ d n M} {j : ℕ}
    (h : IsAbsJNormallyAttracting V T j) :
    IsAbsJNormallyAttracting V (torusToC1 T) j := h

/-- Monotonicity of `PolyVectorField.degLe` in the degree bound. -/
lemma polyDegLe_mono {n m₁ m₂ : ℕ} {P : PolyVectorField n}
    (h : P.degLe m₁) (hm : m₁ ≤ m₂) : P.degLe m₂ :=
  fun i => (h i).trans hm

/-- **Corollary 1.2** (`cor:count`) deduced directly from Theorem 1.1(b):
if a single polynomial vector field `P` of degree `≤ m` on `ℝ^{d+1}` admits infinitely many
pairwise disjoint `C^∞` absolutely `j`-normally attracting invariant `d`-tori, then
`maxNHIToriCount d j m = ⊤`. -/
theorem maxNHIToriCount_eq_top_of_seq {d j m : ℕ}
    (P : PolyVectorField (d + 1)) (hdeg : P.degLe m)
    (T : ℕ → EmbeddedTorus ∞ d (d + 1) Set.univ)
    (hdisj : ∀ a b : ℕ, a ≠ b → Disjoint (T a).carrier (T b).carrier)
    (hnh : ∀ n : ℕ, IsAbsJNormallyAttracting P.eval (T n) j) :
    maxNHIToriCount d j m = ⊤ := by
  classical
  let Sset := {S : Set (Euc (d + 1)) //
    ∃ T' : EmbeddedTorus 1 d (d + 1) Set.univ,
      T'.carrier = S ∧ IsAbsJNormallyHyperbolic P.eval T' j}
  have hmem : ∀ n : ℕ, ∃ T' : EmbeddedTorus 1 d (d + 1) Set.univ,
      T'.carrier = (T n).carrier ∧ IsAbsJNormallyHyperbolic P.eval T' j := fun n =>
    ⟨torusToC1 (T n), rfl, Or.inl (isAbsJNormallyAttracting_toC1 (hnh n))⟩
  let f : ℕ → Sset := fun n => ⟨(T n).carrier, hmem n⟩
  have hne : ∀ n : ℕ, ((T n).carrier).Nonempty := fun n => ⟨(T n).param 0, 0, rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne_ab
    have hcar : (T a).carrier = (T b).carrier := congrArg Subtype.val hab
    have hd : Disjoint (T a).carrier (T b).carrier := hdisj a b hne_ab
    rcases hne a with ⟨x, hx⟩
    exact Set.disjoint_left.mp hd hx (hcar ▸ hx)
  have hinf : Infinite Sset := Infinite.of_injective f hinj
  have hcard : ENat.card Sset = ⊤ := ENat.card_eq_top_of_infinite
  apply eq_top_iff.mpr
  calc (⊤ : ℕ∞) = ENat.card Sset := hcard.symm
    _ ≤ maxNHIToriCount d j m := by
      unfold maxNHIToriCount
      exact le_iSup₂_of_le P hdeg le_rfl

end AttractingTori.Proofs
