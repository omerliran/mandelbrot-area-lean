module

public import MandelbrotArea.ShoreAxisCircuit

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
# Logarithmic coordinates at a finite end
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

/-- The logarithm on the upper half-plane in units of π. -/
@[expose] public def level (w : ℂ) := Complex.log w / (π:ℂ)

/-- Inverse of the logarithmic strip coordinate. -/
@[expose] public def unfoldLevel (z : ℂ) := Complex.exp ((π:ℂ)*z)

/-- The height-one strip chart of the disk relative to an ordered arc. -/
@[expose] public def channel (L R z : ℂ) := level (target L R z)

/-- The inverse chart on the strip and its two boundary lines. -/
@[expose] public def unchannel (L R w : ℂ) := source L R (unfoldLevel w)

/-- Signed period corresponding to the scale factor k. -/
@[expose] public def stride (k : ℝ) := Real.log k / π

public theorem stride_ne (i : 0 < k) (n : k ≠ 1) : stride k ≠ 0 :=
  div_ne_zero (Real.log_ne_zero_of_pos_of_ne_one i n) Real.pi_ne_zero

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
