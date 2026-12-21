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
# Uniform angular control of multiplier excursions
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

@[expose] public def arcs (e : Edge) (s r : ℝ) :=
  {x | x ∈ Ioo (-π) π ∧ s ≤ ‖height e (circleMap 0 r x)‖}

public lemma arc_point (a : 0 ≤ r) (b : r < 1) (x : ℝ) :
    circleMap 0 r x ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_circleMap_zero,abs_of_nonneg a]
  exact b

public lemma arc_continuous (a : 0 ≤ r) (b : r < 1) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    Continuous (fun x ↦ f (circleMap 0 r x)) := by
  exact h.continuousOn.comp_continuous (continuous_circleMap _ _) (arc_point a b)

/-- Uniform in the parent component and in the radius. Angles in radians. -/
public theorem arc_bound (e : Edge) (u : 0 < s) (a : 0 ≤ r) (b : r < 1) :
    volume.real (arcs e s r) ≤ 2*π*(4*ratio e.2/(s+2*ratio e.2)) := by
  have m : MeasurableSet (arcs e s r) := measurable_level isOpen_Ioo
    (arc_continuous a b (height_analytic e)).continuousOn s
  have v := analytic_detector e u
  have g := arc_continuous a b v
  have i : IntegrableOn (fun x ↦ detector e s (circleMap 0 r x)) (Ioo (-π) π) :=
    (g.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have l : Real.circleAverage (detector e s) 0 r = detector e s 0 := by
    apply DiffContOnCl.circleAverage
    apply DifferentiableOn.diffContOnCl
    rw [abs_of_nonneg a]
    exact v.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball b))
  have y := charge m measurableSet_Ioo (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (fun _ h ↦ h.1) i
    (fun x _ ↦ positive u (height_strip e (arc_point a b x)).1)
    (fun x h ↦ detects u (height_strip e (arc_point a b x)).1 h.2)
  rw [Pushforward.circle_constant l,Complex.smul_re,smul_eq_mul] at y
  refine y.trans ?_
  have h := mul_le_mul_of_nonneg_left (origin e u) Real.pi_pos.le
  linear_combination 4*h

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
