module

public import MandelbrotArea.RadialSumAnnulusCap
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

import Mathlib.MeasureTheory.Constructions.HaarToSphere
/-!
# Change of variables with a shared density on the image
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
variable {φ : ℂ → ℝ≥0∞} {G : ι → ℂ → ℂ}

/-- Pull a target density back along the noncritical sheets. -/
public theorem Sheets.change (a : AnalyticOnNhd ℂ f (ball 0 1)) (h : Sheets f P)
    (e : ∀ z ∈ ball (0:ℂ) 1, ENNReal.ofReal (‖deriv g z‖^2) =
      ENNReal.ofReal (‖deriv f z‖^2)*φ (f z)) :
    energy g = ∑' i, ∫⁻ z in f '' P i, φ z := by
  let L := fun z ↦ ENNReal.ofReal (‖deriv g z‖^2)
  have E : (ball (0:ℂ) 1).indicator L = (⋃ i, P i).indicator L := by
    ext z
    by_cases m : z ∈ ⋃ i, P i
    · have v : z ∈ ball (0:ℂ) 1 := (iUnion_subset h.sub) m
      rw [indicator_of_mem m,indicator_of_mem v]
    rw [indicator_of_notMem m]
    by_cases v : z ∈ ball (0:ℂ) 1
    · have u : deriv f z = 0 := by_contra fun t ↦ m (h.cover z v t)
      rw [indicator_of_mem v,show L z = _ from e z v,u]
      simp
    exact indicator_of_notMem v _
  change (∫⁻ z in ball (0:ℂ) 1, L z) = _
  rw [← lintegral_indicator measurableSet_ball,E,
    lintegral_indicator (MeasurableSet.iUnion h.measurable),
    lintegral_iUnion h.measurable h.apart]
  refine tsum_congr fun i ↦ ?_
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (h.measurable i) (h.derivative a i) (h.inj i)]
  apply setLIntegral_congr_fun (h.measurable _)
  intro z m
  simp only [L,e z (h.sub _ m),Complex.fderiv_det (a z (h.sub _ m)).differentiableAt,abs_sq]

public theorem Valence.density (v : Valence I Y d) (u : ∀ i, Sheets (Y i) (W i))
    (n : ℕ) (z : ℂ) :
    (∑ e ∈ I ×ˢ Finset.range n, (Y e.1 '' W e.1 e.2).indicator φ z)
      ≤ (d:ℝ≥0∞)*φ z := by
  simp only [Set.indicator,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  apply Nat.cast_le.mpr
  apply v.overlap u (w:=z)
  intro e h
  obtain ⟨x,y⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_product.mp x).1,y⟩

end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
