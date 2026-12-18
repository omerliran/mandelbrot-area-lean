module

public import MandelbrotArea.LauricellaLocal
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
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Obtaining an equation with a simple root by specializing one coordinate
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Polynomial
public abbrev Base (x : ℂ) := (aeval (R:=ℚ) x).range
public abbrev Plane := Polynomial (Polynomial ℚ)

@[expose] public def plane (T : Plane) (x y : ℂ) :=
  aeval y (T.map (aeval x).toRingHom)

public lemma plane_deriv (T : Plane) (x y : ℂ) :
    HasDerivAt (plane T x) (plane (derivative T) x y) y := by
  unfold plane
  simp only [← derivative_map]
  exact Polynomial.hasDerivAt_aeval _ _

public lemma plane_specialize (T : Plane) (x y : ℂ) :
    plane T x y = aeval y (T.map (aeval x).rangeRestrict.toRingHom) := by
  rw [← aeval_map_algebraMap ℂ y (T.map _),Polynomial.map_map]
  rfl

public lemma simple {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra R ℂ] (h : Injective (algebraMap R ℂ)) (p : IsAlgebraic R y) :
    ∃ U : Polynomial R, aeval y U = 0 ∧ aeval y (derivative U) ≠ 0 := by
  classical
  let P := fun n ↦ ∃ U : Polynomial R, U.natDegree = n ∧ U ≠ 0 ∧ aeval y U = 0
  have g : ∃ n, P n := by
    obtain ⟨U,u,e⟩ := p
    exact ⟨_,U,rfl,u,e⟩
  obtain ⟨U,n,u,e⟩ := Nat.find_spec g
  have z : U.natDegree ≠ 0 := by
    intro b
    have m := eq_C_of_natDegree_eq_zero b
    rw [m,aeval_C] at e
    have o := h (e.trans (map_zero (algebraMap R ℂ)).symm)
    exact u (m.trans (by rw [o,map_zero]))
  refine ⟨U,e,fun q ↦ ?_⟩
  have l := natDegree_derivative_lt z
  rw [n] at l
  exact Nat.find_min g l ⟨_,rfl,mt derivative_eq_zero.mp z,q⟩

public theorem simple_plane (p : IsAlgebraic (Base x) y) :
    ∃ T : Plane, plane T x y = 0 ∧ plane (derivative T) x y ≠ 0 := by
  obtain ⟨U,g,h⟩ := simple (fun _ _ h ↦ Subtype.ext h) p
  obtain ⟨T,rfl⟩ := Polynomial.map_surjective (aeval x).rangeRestrict.toRingHom
    (aeval x).rangeRestrict_surjective U
  rw [derivative_map] at h
  exact ⟨T,(plane_specialize T x y).trans g, by rwa [plane_specialize]⟩

end
end MandelbrotArea.Lauricella
