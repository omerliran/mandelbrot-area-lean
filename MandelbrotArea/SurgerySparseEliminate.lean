module

public import MandelbrotArea.SurgerySparseVisible
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# No summable sequence along a full postcritical trajectory
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Envelope Renorm.Expansion Renorm.Julia
open SummableOrbit

namespace Diffuse

variable {c x y z w : ℂ} {n i j k m q : ℕ} {s t : ℤ}
  {r R A C B ε δ : ℝ} {a b u : ℤ → ℂ} {Z : ℕ → ℂ}


/-- The cyclic convolution argument applies to *any* limiting trajectory
in the postcritical set, even when its weights may vanish a priori. -/
public theorem Bilateral.elim (H : Bilateral c u b) (g : InfiniteReturns c) : False := by
  have F (i j : ℤ) (v : i < j) : u i ≠ u j := by
    intro f
    have k := H.move i (j-i).toNat
    rw [show i+((j-i).toNat:ℤ)=j by omega,← f] at k
    exact no_periodic g (H.inside i) (by omega) k.symm
  have J : Injective u := by
    intro i j l
    rcases lt_trichotomy i j with k|k|k
    · exact (F i j k l).elim
    · exact k
    exact (F j i k l.symm).elim
  refine impossible g.exceptional_mem.1 ?_ H.step J (H.visible g) H.finite H.factor (H.live g)
  exact fun t k ↦ orbit_closed_bound g (orbit_closed_forward (H.inside t) k)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
