module

public import MandelbrotArea.EdgePoissonBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import Mathlib.Topology.Maps.Proper.Basic

public import Ray.Schwarz.Mobius
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Convex.Contractible

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.AbsMax
public import Ray.Analytic.ConjConj
public import Mathlib.Topology.Piecewise

/-!
# The upper half disk and the scalar correction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval

variable {U V W B D : Set ℂ} {a b c x y z w : ℂ} {r s t : ℝ} {P Q f g h φ ψ : ℂ → ℂ}
  {ι : Type} {L : Ultrafilter ι} {F H : ι → ℂ → ℂ}

  {R ε : ℝ} {C u v : ℂ → ℂ}

  {h₁ h₂ V₁ V₂ : ℂ → ℝ}

/-- Upper half of the centered ball. -/
@[expose] public def upperPart (R : ℝ) := ball (0:ℂ) R ∩ {z | 0 < z.im}

/-- The closed upper half ball. -/
@[expose] public def upperClosed (R : ℝ) := closedBall (0:ℂ) R ∩ {z | 0 ≤ z.im}

/-- Analytic function with the odd extension of the real part. -/
@[expose] public def oddReal (G : ℂ → ℂ) (z : ℂ) := G z - conj (G (conj z))

/-- Normalize a holomorphic function by the odd real part. -/
@[expose] public def corrected (u G : ℂ → ℂ) (z : ℂ) :=
  u z * Complex.exp (-oddReal G z)

/-- Scalar data on the closed disk. -/
@[expose] public def adjusted (h V : ℂ → ℝ) (z : ℂ) :=
  Real.exp (h z + V (conj z) - V z)

/-- The hypotheses on the upper half disk. Only the modulus
has a prescribed extension. -/
public structure HalfData (R : ℝ) (u : ℂ → ℂ) (h : ℂ → ℝ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ u (upperPart R)
  scalar : ContinuousOn h (closedBall 0 R)
  upper : ∀ z ∈ closedBall (0:ℂ) R, 0 < z.im → Real.exp (h z) = ‖u z‖
  lower : ∀ z ∈ closedBall (0:ℂ) R, z.im ≤ 0 → h z = 0

/-- Analytic continuation with reciprocal reflection. -/
public structure Across (x : ℂ) (R : ℝ) (u g : ℂ → ℂ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ g (ball x R)
  agree : ∀ z ∈ ball x R, 0 < z.im → g z = u z
  reflect : ∀ z ∈ ball x R, g z * conj (g (conj z)) = 1

public theorem upper_subset (R : ℝ) : upperPart R ⊆ upperClosed R :=
  fun z j => ⟨ball_subset_closedBall j.1,(show 0 < z.im from j.2).le⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
