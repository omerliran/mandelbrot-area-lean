module

public import MandelbrotArea.RadialSumReciprocalSheets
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
# Counting the area of the analytic sheets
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

@[expose] public def energy (f : ℂ → ℂ) :=
  ∫⁻ z in ball (0:ℂ) 1, ENNReal.ofReal (‖deriv f z‖^2)

public lemma Sheets.derivative (a : AnalyticOnNhd ℂ f (ball 0 1)) (h : Sheets f P)
    (i : ℕ) : ∀ z ∈ P i, HasFDerivWithinAt f (fderiv ℝ f z) (P i) z := by
  intro z m
  exact ((a z (h.sub _ m)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt

public lemma Sheets.image (a : AnalyticOnNhd ℂ f (ball 0 1)) (h : Sheets f P)
    (i : ℕ) : MeasurableSet (f '' P i) :=
  measurable_image_of_fderivWithin (h.measurable i) (h.derivative a i) (h.inj i)

public theorem Sheets.energy_eq (a : AnalyticOnNhd ℂ f (ball 0 1)) (h : Sheets f P) :
    energy f = ∑' i, volume (f '' P i) := by
  let g := fun z ↦ ENNReal.ofReal (‖deriv f z‖^2)
  have E : (ball (0:ℂ) 1).indicator g = (⋃ i, P i).indicator g := by
    ext z
    by_cases m : z ∈ ⋃ i, P i
    · have v : z ∈ ball (0:ℂ) 1 := (iUnion_subset h.sub) m
      rw [indicator_of_mem m,indicator_of_mem v]
    rw [indicator_of_notMem m]
    by_cases v : z ∈ ball (0:ℂ) 1
    · have e : deriv f z = 0 := by_contra fun e ↦ m (h.cover z v e)
      simp [indicator_of_mem v,g,e]
    exact indicator_of_notMem v _
  change (∫⁻ z in ball (0:ℂ) 1, g z) = _
  rw [← lintegral_indicator measurableSet_ball,E,
    lintegral_indicator (MeasurableSet.iUnion h.measurable),
    lintegral_iUnion h.measurable h.apart]
  refine tsum_congr fun i ↦ ?_
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume
    (h.measurable i) (h.derivative a i) (h.inj i)]
  apply setLIntegral_congr_fun (h.measurable _)
  intro z m
  simp only [g,Complex.fderiv_det (a z (h.sub _ m)).differentiableAt,abs_sq]

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
