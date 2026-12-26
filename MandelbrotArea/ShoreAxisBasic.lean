module

public import MandelbrotArea.ClosedShoreMain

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
# Upper half-plane coordinates based at both endpoints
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

/-- An ordered pair of distinct points on the circle. -/
public structure Ends (L R : ℂ) : Prop where
  left : ‖L‖ = 1
  right : ‖R‖ = 1
  distinct : L ≠ R

/-- Upper half-plane coordinate with left endpoint at zero
and right endpoint at infinity. -/
@[expose] public def target (L R z : ℂ) := flatten R z - flatten R L

/-- Inverse of the endpoint coordinate. -/
@[expose] public def source (L R w : ℂ) := bend R (w + flatten R L)

public theorem Segment.ordered (d : Segment b A l r) :
    Ends (arcPoint b l) (arcPoint b r) :=
  ⟨arcPoint_unit d.pole l,arcPoint_unit d.pole r,fun h => d.proper.ne (arcPoint_inj d.pole h)⟩

public theorem Ends.zero_im (d : Ends L₀ R₀) :
    (flatten R₀ L₀).im = 0 := by
  rw [flatten_im d.right,d.left,one_pow,sub_self,zero_div]

public theorem Ends.height (d : Ends L₀ R₀) (z : ℂ) :
    (target L₀ R₀ z).im = (flatten R₀ z).im := by
  rw [target,Complex.sub_im,d.zero_im,sub_zero]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
