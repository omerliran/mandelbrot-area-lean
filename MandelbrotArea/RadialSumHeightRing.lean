module

public import MandelbrotArea.RadialSumHeightOrigin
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
# Excursion area on an outer annulus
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

@[expose] public def excursion (e : Edge) (s : ℝ) :=
  {z | z ∈ ball (0:ℂ) 1 ∧ s ≤ ‖height e z‖}

public lemma excursion_measurable (e : Edge) (s : ℝ) :
    MeasurableSet (excursion e s) :=
  measurable_level isOpen_ball (height_analytic e).continuousOn s

public lemma radial_floor (u : 0 < s) (h : z ∈ excursion e s) :
    (s - 2*ratio e.2)/(s+2*ratio e.2) ≤ ‖z‖ := by
  have q := ratio_positive e.2
  rw [div_le_iff₀ (by positivity)]
  linarith only [excursion_radius e h.1,
    mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr (mem_ball_zero_iff.mp h.1).le)]

/-- Excursion area from the thin outer annulus only. -/
public lemma annulus (e : Edge) (u : 0 < s) (a : 0 ≤ r) (b : r ≤ 1)
    (t : ∀ z ∈ excursion e s, r ≤ ‖z‖) :
    volume.real (excursion e s) ≤ (1-r^2)*π*(4*ratio e.2/(s+2*ratio e.2)) := by
  have i : IntegrableOn (detector e s) (ball 0 1) :=
    Surgery.Mean.integrable (analytic_detector e u).continuousOn (fun _ h ↦ detector_cap e u h)
  have j := ball_subset_ball (x:=(0:ℂ)) b
  have h : excursion e s ⊆ ball (0:ℂ) 1 \ ball 0 r :=
    fun z y ↦ ⟨y.1,fun l ↦ (t z y).not_gt (mem_ball_zero_iff.mp l)⟩
  have n : volume (ball (0:ℂ) 1 \ ball 0 r) ≠ ∞ :=
    (measure_mono sdiff_subset).trans_lt measure_ball_lt_top |>.ne
  have y := charge (excursion_measurable e s) (measurableSet_ball.diff measurableSet_ball)
    n h (i.mono_set sdiff_subset) (fun _ a ↦ positive u (height_strip e a.1).1)
    (fun _ a ↦ detects u (height_strip e a.1).1 a.2)
  rw [setIntegral_sdiff measurableSet_ball i j,
    Surgery.Mean.disk zero_le_one (analytic_detector e u) (fun _ h ↦ detector_cap e u h),
    Surgery.Mean.disk a ((analytic_detector e u).mono j) (fun _ h ↦ detector_cap e u (j h)),
    Complex.sub_re,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul] at y
  refine y.trans ?_
  have p : 0 ≤ 1-r^2 := by nlinarith only [a,b]
  have g := mul_le_mul_of_nonneg_left (origin e u) (mul_nonneg p Real.pi_pos.le)
  linear_combination 2*g

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
