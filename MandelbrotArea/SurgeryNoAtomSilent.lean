module

public import MandelbrotArea.SurgeryNoAtomEnvelope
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
# Vanishing along a backward sequence of pushforwards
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


variable {p d : ℕ → ℂ} {v : ℕ → ℕ → ℂ}

/-- A family of atomic quadratic differentials forming a backwards
orbit under pushforward must all vanish on the exterior annulus. -/
public theorem silent (a : c ∈ M) (h : Summable d) (u : ∀ n i, ‖v n i‖ ≤ ‖d i‖)
    (g : Inside c p)
    (r : ∀ n : ℕ, ∀ y, Esc c y →
      transform p (v (n+1)) y + transform p (v (n+1)) (-y) =
        (2*y)^2 * transform p (v n) (quad c y)) (n : ℕ) : Silent p (v n) := by
  refine ⟨g.norm,(small h u n).of_norm,?_⟩
  intro w lo hi
  have L : (envelope p v w : ℂ) = 0 := by
    refine vanishing_le a (weighted_charge p h.norm) (charge h u g) ?_ lo hi
    intro y e
    have t := SummableOrbit.forward a e
    have o : Esc c (-y) := Esc.back (by simpa [quad] using t)
    have P (z : ℂ) (l : Esc c z) : ‖(envelope p v z : ℂ)‖ = envelope p v z :=
      (Complex.norm_real _).trans (Real.norm_of_nonneg ((norm_nonneg _).trans (major h u g l 0)))
    rw [norm_mul,P _ t,P _ e,P _ o]
    change ‖(2*y)^2‖ * (⨆ j, ‖transform p (v j) (quad c y)‖) ≤ _
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
    apply ciSup_le
    intro j
    rw [← norm_mul,← r j y e]
    exact (norm_add_le _ _).trans (add_le_add (major h u g e _) (major h u g o _))
  exact norm_le_zero_iff.mp ((major h u g ⟨0,lo.le⟩ n).trans_eq (Complex.ofReal_eq_zero.mp L))
end Diffuse

end
end MandelbrotArea.Periods.Surgery.RootFloor
