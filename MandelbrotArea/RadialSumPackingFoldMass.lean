module

public import MandelbrotArea.RadialSumPackingFoldChild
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

import Mathlib.Analysis.Complex.Poisson
/-!
# Exact transmission of the Dirichlet integral on the packed disks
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


namespace Fold
variable {Q K B₀ E J T₀ : ℝ} {v' : Turn}
variable {e : Edge} {h g₀ : ℂ → ℂ}

@[expose] public def portion (f : ℂ → ℂ) (D : Set ℂ) :=
  ∫⁻ z in D, ENNReal.ofReal (‖deriv f z‖^2)

public theorem one (a : Scale s) (v : Turn) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    ENNReal.ofReal (s^2) * energy (child s v f) = portion f (disk s v) := by
  have H (x : ℂ) (_ : x ∈ ball (0:ℂ) 1) : HasFDerivWithinAt (insert s v)
      (fderiv ℝ (insert s v) x) (ball 0 1) x :=
    (((entire s v x).differentiableAt.restrictScalars ℝ).hasFDerivAt).hasFDerivWithinAt
  rw [energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,portion,← image a v,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_ball H
      (injective a v).injOn]
  apply setLIntegral_congr_fun measurableSet_ball
  intro z m
  simp only [Complex.fderiv_det (entire s v z).differentiableAt,abs_sq]
  rw [(insertion s v z).deriv,
    slope_norm a,(child_deriv a v (h _ (maps a v m)).differentiableAt).deriv,
    norm_mul,norm_mul,norm_neg,unit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (sq_nonneg _),
    radius,ratio]
  congr 1
  ring

public theorem all (a : Scale s) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    ENNReal.ofReal (s^2) * (∑' v, energy (child s v f)) =
      portion f (⋃ v, disk s v) := by
  have i : Injective (fun v : Turn ↦ target (first,v)) :=
    fun _ _ e ↦ congrArg Prod.snd (Affine.distinct e)
  have : Countable Turn := i.countable
  rw [portion,lintegral_iUnion (s:=disk s) (fun _ ↦ measurableSet_ball) (disjoint a),
    ← ENNReal.tsum_mul_left]
  exact tsum_congr fun v ↦ one a v h

public theorem inequality (a : Scale s) (h : AnalyticOnNhd ℂ f (ball 0 1)) :
    ENNReal.ofReal (s^2) * (∑' v, energy (child s v f)) ≤ energy f := by
  rw [all a h]
  exact lintegral_mono_set (iUnion_subset (inside a))

end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
