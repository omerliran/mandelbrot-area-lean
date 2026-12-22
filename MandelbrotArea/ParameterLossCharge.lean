module

public import MandelbrotArea.ParameterWindowSummable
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

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.Bochner.Set

import all MandelbrotArea.Rate

/-!
# Area cost of nearby escape disks up to a variable cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods
noncomputable section
open Renorm Renorm.Visits
namespace Loss
variable {c x y z w : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}

open Punctures.Contacts
open Finset (range)
variable {a b : ℕ → ℝ}
variable {S : ℕ → Set ℂ} {t u : ℝ}
open Window (size depth)

@[expose] public def toll (T : Set ℂ) (i : ℕ) (x : ℂ) :=
  (enlarge T (scale i)).indicator (fun _ ↦ (1/2:ℝ)^i) x

@[expose] public def cost (T : Set ℂ) (m : ℕ) (x : ℂ) :=
  ∑ i ∈ range (m+1), toll T i x

public lemma measurable (T : Set ℂ) (i : ℕ) : Measurable (toll T i) :=
  measurable_const.indicator (enlarge_open _ _).measurableSet

public lemma toll_nonneg (T : Set ℂ) (i : ℕ) (x : ℂ) : 0 ≤ toll T i x :=
  indicator_nonneg (fun _ _ ↦ by positivity) _

public lemma cost_nonneg (T : Set ℂ) (m : ℕ) (x : ℂ) : 0 ≤ cost T m x :=
  Finset.sum_nonneg (fun i _ ↦ toll_nonneg T i x)

public lemma cost_measurable (T : Set ℂ) (m : ℕ) : Measurable (cost T m) :=
  Finset.measurable_fun_sum _ (fun i _ ↦ measurable T i)

public theorem toll_bound (T : Set ℂ) (i : ℕ) :
    ∫⁻ x, ENNReal.ofReal (toll T i x) ∂volume ≤ ENNReal.ofReal (1024^2*(2:ℝ)^i)*volume T := by
  have h : 1 ≤ scale i := by
    unfold scale
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  have e (x : ℂ) : ENNReal.ofReal (toll T i x) = (enlarge T (scale i)).indicator
      (fun _ ↦ ENNReal.ofReal ((1/2:ℝ)^i)) x := by
    simp only [toll,indicator]
    split <;> simp
  simp_rw [e]
  rw [lintegral_indicator (enlarge_open _ _).measurableSet,setLIntegral_const]
  apply (mul_le_mul_right (enlarge_area T h) _).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have v : (1/2:ℝ)^i * (4*scale i)^2 = 1024^2*2^i := by
    rw [scale,← mul_assoc,mul_pow,← pow_mul,Nat.mul_comm i 2,pow_mul,
      mul_left_comm,← mul_pow]
    norm_num
  rw [v]
end Loss
end
end MandelbrotArea.Periods
