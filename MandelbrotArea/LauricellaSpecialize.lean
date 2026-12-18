module

public import MandelbrotArea.LauricellaOperations
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Algebraic values and derivatives on the regular locus
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Polynomial
variable {T : Plane}

public lemma plane_algebraic (p : plane T x y = 0) (h : plane (derivative T) x y ≠ 0) :
    IsAlgebraic (Base x) y := by
  rw [plane_specialize] at p h
  rw [← derivative_map] at h
  refine ⟨_,fun q ↦ h ?_,p⟩
  rw [q,map_zero,map_zero]

public lemma specialize_alg (e : x ∈ K) (p : IsAlgebraic (Base x) y) : y ∈ K := by
  have u : Base x ≤ K.toSubalgebra := by
    unfold Base
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact Algebra.adjoin_le (singleton_subset_iff.mpr e)
  have : Algebra.IsAlgebraic ℚ (Base x) := by
    constructor
    intro a
    apply (isAlgebraic_algebraMap_iff (S:=Base x) (A:=ℂ) (fun _ _ h ↦ Subtype.ext h)).mp
    exact mem_algebraicClosure_iff.mp (u a.property)
  exact mem_algebraicClosure_iff.mpr (p.restrictScalars ℚ)

public lemma plane_slope (p : ∀ᶠ z in 𝓝 x, plane T z (f z) = 0)
    (h : plane (derivative T) x (f x) ≠ 0) (q : DifferentiableAt ℂ f x) :
    IsAlgebraic (Base x) (deriv f x) := by
  have g : (fun z ↦ plane T z (f z)) =ᶠ[𝓝 x] (fun _ ↦ 0) := p
  have e := plane_algebraic g.eq_of_nhds h
  have d := (plane_differential T e q).2.1
  rw [g.deriv_eq,deriv_const,(plane_deriv T x (f x)).deriv,zero_sub] at d
  have a := (plane_differential (derivative T) e q).1
  have s := a.inv.mul d.neg
  rwa [neg_neg,inv_mul_cancel_left₀ h] at s

public theorem of_plane (e : IsOpen S) (g : ∀ x ∈ S, ContinuousAt f x)
    (p : ∀ x ∈ S, plane T x (f x) = 0) (h : ∀ x ∈ S, plane (derivative T) x (f x) ≠ 0) :
    Regular S f := by
  have s : Scalar S f := fun x m ↦ ⟨g x m, fun k ↦
    specialize_alg k (plane_algebraic (p x m) (h x m))⟩
  refine ⟨e,s,_,plane_expand T s,?_,?_⟩
  · intro x _ z hz
    simp only [add_sub_cancel]
    exact p _ hz
  · intro x m
    have d := (plane_deriv T x (f x+0)).comp 0 ((hasDerivAt_id' (0:ℂ)).const_add (f x))
    simp only [add_zero,mul_one,comp_def] at d
    simp only [add_zero]
    rw [d.deriv]
    exact h x m

end
end MandelbrotArea.Lauricella
