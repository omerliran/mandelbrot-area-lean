module

public import MandelbrotArea.StripCollarFiber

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

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Relative positions of two ideal intervals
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

  {L₀ R₀ : ℂ}

  {k a₀ : ℝ}

  {p η : ℝ}

  {L₁ R₁ L₂ R₂ : ℂ} {q p₁ q₁ : ℝ}

/-- On passing from the positive ideal interval to the interval
$(-q,-p)$, the factors of the normalized coordinate change. -/
@[expose] public def across (p q k : ℝ) (z : ℂ) :=
  -(k:ℂ) * ((z + (q:ℂ)) / (z + (p:ℂ)))

/-- Horizontal length on the opposite line of the logarithmic strip. -/
@[expose] public def reach (p q : ℝ) := Real.log (q/p) / π

/-- The real-to-imaginary ratio in a coordinate whose distinguished
interval is the positive half-axis. -/
@[expose] public def rankAt (L R z : ℂ) :=
  (target L R z).re / (target L R z).im

/-- Two disjoint lifted ends, seen in one another's coordinates.
Their first and second positive radii are p and q. -/
public structure Opposite (L R S T : ℂ) (p q k : ℝ) : Prop where
  first : Ends L R
  second : Ends S T
  apart : R ≠ T
  near_pos : 0 < p
  far : p < q
  factor : 0 < k
  left : target L R S = -(q:ℂ)
  right : target L R T = -(p:ℂ)
  reverse : target S T R = -(k:ℂ)
  off : S ≠ R
  away : L ≠ T

public theorem Opposite.far_pos (d : Opposite L₀ R₀ L₁ R₁ p q k) : 0 < q :=
  d.near_pos.trans d.far

public theorem Opposite.length_pos (d : Opposite L₀ R₀ L₁ R₁ p q k) : 0 < reach p q :=
  div_pos (Real.log_pos ((one_lt_div d.near_pos).mpr d.far)) Real.pi_pos

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
