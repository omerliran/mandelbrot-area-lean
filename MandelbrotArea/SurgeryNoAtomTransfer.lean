module

public import MandelbrotArea.SurgeryNoAtomSilent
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
# Cancellation at the critical value for adjacent transforms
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


variable {p d e : ℕ → ℂ}

/-- The next member of the family pushes to the preceding one when
the total coefficient of the target vanishes. -/
public lemma transfer (a : c ∈ M) (U : Inside c p) (D : HasSum d 0)
    (E : Summable e) (g : Equiv.Perm ℕ)
    (v : ∀ i, p (g i) = quad c (p i)) (w : ∀ i, e i = 2*p i*d (g i))
    (z : ℂ) (h : Esc c z) :
    transform p e z + transform p e (-z) = (2*z)^2 * transform p d (quad c z) := by
  have H := SummableOrbit.forward a h
  have t : Esc c (-z) := Esc.back (by simpa [quad] using H)
  have M := (terms U E.norm h).hasSum.add (terms U E.norm t).hasSum
  have I := g.hasSum_iff.mpr
    ((terms U D.summable.norm H).hasSum.sub (D.div_const (quad c z - c)))
  simp only [zero_div,sub_zero] at I
  apply M.unique
  refine (I.mul_left ((2*z)^2)).congr_fun ?_
  intro i
  have Q := U.ne H (g i)
  rw [v] at Q
  simp only [Function.comp_apply,v]
  exact SummableOrbit.step (w i) (U.ne h i) (U.ne t i) Q ((crit_inside a).ne H 0)
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
