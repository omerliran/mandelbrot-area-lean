module

public import MandelbrotArea.SurgeryRootFloorShiftCoefficients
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

/-!
# Noncancellation on a single two-sided orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

public lemma path_zero (c x : ℂ) (Z : ℕ → ℂ) : path c x Z 0 = x := rfl

public lemma coeff_zero (c x : ℂ) (Z : ℕ → ℂ) : coeff c x Z 0 = 1 := by
  simp [coeff,mulAt,orbit]

public lemma Past.inside (H : Past c x Z) (s : InfiniteReturns c) (t : ℤ) (k : ℕ) :
    ‖(quad c)^[k] (path c x Z t)‖ ≤ 2 :=
  orbit_closed_bound s (orbit_closed_forward (H.path_orbit t) k)

/-- The complex derivatives from the infinite past, the unit at
the endpoint and the reciprocal forward derivatives cannot cancel. -/
public theorem Past.nonzero (H : Past c x Z) (s : InfiniteReturns c)
    (h : ¬Light c x) : (∑' t, coeff c x Z t) ≠ 0 := by
  intro v
  have S : HasSum (coeff c x Z) 0 := v ▸ (H.coeff_sum s h).hasSum
  have j := shift_atom s.exceptional_mem.1 Equiv.intEquivNat.symm
    (path c x Z) _ (H.inside s) S (Equiv.addRight 1) H.path_step
    (H.coeff_step s h) (heavy_visible s h)
  have t := j.tsum_eq
  rw [tsum_eq_single 0,ite_eq_left (path_zero _ _ _),coeff_zero] at t
  · exact one_ne_zero t
  intro i p
  exact ite_eq_right (H.simple s i p)

end
end MandelbrotArea.Periods.Surgery.RootFloor
