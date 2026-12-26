module

public import MandelbrotArea.ReturnFrameAmple
public import MandelbrotArea.GeneralFilled
public import MandelbrotArea.SolidIntersections
public import MandelbrotArea.IsolatedInvariant
public import MandelbrotArea.SolidDisk
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Connected limits of normalized returns on a common parameter sequence
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate

variable {m n i j k N : ℕ} {D E V U W K H A B S T : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ} {b : Sizes} {ι : Type*} {u : Ultrafilter ι}
  {P Q R : ι → ℂ → ℂ} {X : ι → ℂ} {M J : ι → ℕ}

/-- Joint convergence at every interior point, along one ultrafilter.
The functions need not converge at the frontier. -/
@[expose] public def Along (u : Ultrafilter ι) (R : ι → ℂ → ℂ) (f : ℂ → ℂ) (E : Set ℂ) :=
  ∀ ⦃z : ℂ⦄, z ∈ E → ∀ ⦃Z : ι → ℂ⦄, Tendsto Z (u : Filter ι) (𝓝 z) →
    Tendsto (fun i => R i (Z i)) (u : Filter ι) (𝓝 (f z))

/-- A connected quadratic-like limit with the same symmetry as an
even polynomial. This definition has no global analyticity condition. -/
public structure Model (f : ℂ → ℂ) (E V : Set ℂ) : Prop where
  quad : QuadraticLike f E V
  critical : 0 ∈ filled f E
  neg : ∀ z ∈ E, -z ∈ E ∧ f (-z) = f z
  fiber : ∀ z ∈ E, ∀ w ∈ E, f z = f w → z = w ∨ z = -w

public lemma Model.forward (_h : Model f E V) : MapsTo f (filled f E) (filled f E) := by
  intro x p j
  rw [← iterate_succ_apply]
  exact p _

public lemma Model.inside (_h : Model f E V) : filled f E ⊆ E := fun _ p => p 0

public lemma Model.compact (h : Model f E V) : IsCompact (filled f E) := h.quad.compact

public lemma Model.value (h : Model f E V) : f 0 ∈ filled f E := h.forward h.critical

public lemma Model.maps (h : Model f E V) : MapsTo f E V := h.quad.maps

public lemma Model.mem (h : Model f E V) : (0:ℂ) ∈ E := h.inside h.critical

public lemma Model.back (_h : Model f E V) (p : x ∈ E) (t : f x ∈ filled f E) :
    x ∈ filled f E := by
  rintro (_|j)
  · exact p
  rw [iterate_succ_apply]
  exact t j

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
