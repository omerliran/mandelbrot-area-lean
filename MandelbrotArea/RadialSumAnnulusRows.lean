module

public import MandelbrotArea.RadialSumAnnulusBergman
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
import Mathlib.Analysis.Complex.HasPrimitives
/-!
# Every inverse moment as an absolutely summable series of Taylor rows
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

namespace Moments
variable {l : ℕ} {w₀ : ℝ}

@[expose] public def row (k : ℕ) (x : Other × ℕ) : ℝ :=
  π * ‖coeff (field x.1 k) x.2‖^2 / (x.2+1)

public lemma row_nonneg (k : ℕ) (x : Other × ℕ) : 0 ≤ row k x := by
  unfold row
  positivity

public theorem per_component (i : Other) (k : ℕ) :
    (∫⁻ c in i.val.val, ENNReal.ofReal (weight c ^ k)) =
      ∑' j, ENNReal.ofReal (row k (i,j)) := by
  have a := dirichlet i.val
  have y : ∀ z ∈ ball (0:ℂ) 1,
      HasFDerivWithinAt (extended i.val) (fderiv ℝ (extended i.val) z) (ball 0 1) z :=
    fun z h ↦ ((a z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  rw [← image i.val,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    measurableSet_ball y (one_to_one _)]
  simp only [row]
  rw [← bergman (field_analytic i k)]
  apply setLIntegral_congr_fun measurableSet_ball
  intro z h
  simp only [Complex.fderiv_det (a z h).differentiableAt,abs_sq,
    ← ENNReal.ofReal_mul (sq_nonneg _),field,weight,norm_mul,norm_pow,norm_inv,mul_pow]
  rw [pow_right_comm _ 2 k]

public theorem total (k : ℕ) : HasSum (row k) (moment k) := by
  have e : ENNReal.ofReal (moment k) = ∑' x : Other × ℕ, ENNReal.ofReal (row k x) := by
    have y : Pairwise (Function.onFun Disjoint (fun i : Other ↦ i.val.val)) :=
      fun i j h ↦ components_disjoint i.val.property j.val.property
        (fun l ↦ h (Subtype.ext (Subtype.ext l)))
    rw [moment,ofReal_integral_eq_lintegral_ofReal (integrable k)
      (Eventually.of_forall (power_nonneg k)),union,lintegral_iUnion
      (fun i ↦ (component_open i.val.property).measurableSet) y]
    simp only [per_component]
    exact ENNReal.tsum_prod.symm
  have f := e.symm.trans_ne ENNReal.ofReal_ne_top
  have t := ENNReal.summable_toReal f
  have l := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_ofReal (positive k),ENNReal.tsum_toReal_eq
    (fun _ ↦ ENNReal.ofReal_ne_top)] at l
  rw [l]
  simpa only [ENNReal.toReal_ofReal (row_nonneg _ _)] using t.hasSum

end Moments
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
