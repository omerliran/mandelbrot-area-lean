module

public import MandelbrotArea.EndStripShift
public import MandelbrotArea.FaberNoiseLinear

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
# Dirichlet data on a disk and the affine barrier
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

/-- An analytic function on the ball whose real part has the given
continuous boundary data. Only the real part is extended to the circle. -/
public structure RealTrace (R : ℝ) (h : ℂ → ℝ) (G : ℂ → ℂ) (V : ℂ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ G (ball 0 R)
  continuous : ContinuousOn V (closedBall 0 R)
  inner : EqOn V (fun z => (G z).re) (ball 0 R)
  outer : EqOn V h (sphere 0 R)

/-- The squared distance to b on the sphere, continued as a real affine function. -/
@[expose] public def support (R : ℝ) (b z : ℂ) : ℝ := 2 * (R^2 - (z * conj b).re)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
