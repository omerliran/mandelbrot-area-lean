module

public import MandelbrotArea.LiftedArcPeriod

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
# Real coordinates on a proper ideal arc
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

  {δ : ℝ} {A J : Set ℂ}

  {l h₀ α β : ℝ}

/-- Cayley map carrying the chosen ideal point to infinity. -/
@[expose] public def flatten (b z : ℂ) := Complex.I * (b + z) / (b - z)

/-- Inverse Cayley map at the same ideal point. -/
@[expose] public def bend (b w : ℂ) := b * (w - Complex.I) / (w + Complex.I)

/-- Coordinate on the punctured circle. -/
@[expose] public def linearize (b z : ℂ) : ℝ := (flatten b z).re

/-- Return from the real coordinate to the circle. -/
@[expose] public def arcPoint (b : ℂ) (s : ℝ) := bend b (s:ℂ)

/-- A choice of endpoints in a finite chart for the arc A.
The ambient pole is excluded from its closure. -/
public structure Segment (b : ℂ) (A : Set ℂ) (l r : ℝ) : Prop where
  pole : ‖b‖ = 1
  proper : l < r
  arc : A = arcPoint b '' Ioo l r
  full : closure A = arcPoint b '' Icc l r

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
