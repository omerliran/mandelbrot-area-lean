module

public import MandelbrotArea.RadialSumHeightRing
public import MandelbrotArea.RadialSumHeightArc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Constructions

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Misc.Complex
import Ray.Koebe.DiskArea

/-!
# Quadratic decay in the contact derivative
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Affine

namespace Quadratic
open scoped Classical
variable {s₁ s₂ : ℕ} {x₀ y₀ : ℂ}

variable {v : Turn} {Z L H : ℂ → ℂ} {t δ M : ℝ}

namespace Reciprocal
open scoped ENNReal
variable {ι : Type} {Y : ι → ℂ → ℂ} {I : Finset ι} {S D : Set ℂ} {A C : ℝ}
open TracePair TracePair.Moving

variable {P : ℕ → Set ℂ} {W : ι → ℕ → Set ℂ}

namespace Spread
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}

variable {e : Edge} {h g₀ : ℂ → ℂ}

/-- Above twice the contact derivative, the radial and angular losses
have the same scale, and their product is summable over the turns. -/
public theorem refined_area (e : Edge) (u : 2*ratio e.2 ≤ s) :
    volume.real (excursion e s) ≤ 32*π*s*(ratio e.2)^2/(s+2*ratio e.2)^3 := by
  have p := ratio_positive e.2
  have v : 0 < s := (by positivity : 0 < 2*ratio e.2).trans_le u
  have d : 0 < s+2*ratio e.2 := by positivity
  have y := annulus e v (div_nonneg (sub_nonneg.mpr u) d.le)
    ((div_le_one d).mpr (by linarith only [p])) (fun _ h ↦ radial_floor v h)
  apply y.trans_eq
  field_simp
  ring

public theorem area_bound (e : Edge) (u : 0 < s) :
    volume.real (excursion e s) ≤ 32*π/s^2*(ratio e.2)^2 := by
  have p := ratio_positive e.2
  have d : 0 < s+2*ratio e.2 := by positivity
  rcases le_total (2*ratio e.2) s with h|h
  · apply (refined_area e h).trans
    calc
      _ ≤ 32*π*s*(ratio e.2)^2/s^3 := by
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by field_simp
  · apply (annulus e u le_rfl zero_le_one (fun z _ ↦ norm_nonneg z)).trans
    calc
      _ ≤ 1*π*2 := by
        simp only [zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
        gcongr
        rw [div_le_iff₀ d]
        linarith only [u]
      _ ≤ _ := by
        have l := pow_le_pow_left₀ u.le h 2
        field_simp
        nlinarith only [l,sq_nonneg (ratio e.2)]

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
