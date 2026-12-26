module

public import MandelbrotArea.StripCollarBasic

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
# Boundary values of disk projections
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

/-- The value of a disk projection seen from inside. Only used at interior
points or on arcs where an analytic extension has been constructed. -/
@[expose] public def rimValue (P : ℂ → ℂ) (x : ℂ) :=
  limUnder (𝓝[disk] x) P

public theorem Projection.rim (p₀ : Projection U P) (i : x ∈ disk) :
    rimValue P x = P x := by
  rw [rimValue,nhdsWithin_eq_nhds.mpr (open_disk.mem_nhds i)]
  exact (p₀.analytic _ i).continuousAt.tendsto.limUnder_eq

public theorem rim_of_extension (i : x ∈ closedBall (0:ℂ) 1)
    (a : AnalyticAt ℂ f x) (e : f =ᶠ[𝓝[disk] x] P) :
    rimValue P x = f x := by
  have j : x ∈ closure disk := by
    rw [disk,closure_ball _ one_ne_zero]
    exact i
  have : (𝓝[disk] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp j
  exact (a.continuousAt.continuousWithinAt.tendsto.congr' e).limUnder_eq

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
