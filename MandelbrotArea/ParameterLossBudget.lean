module

public import MandelbrotArea.ParameterLossCharge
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
# A uniform normalized cost for every cutoff and every measurable shell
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

public lemma geometric (m : ℕ) :
    ∑ i ∈ range (m+1), 1024^2*(2:ℝ)^i = 1024^2*(2^(m+1)-1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ,ih,pow_succ _ (m+1)]
    ring

public theorem cost_bound (T : Set ℂ) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (cost T m x) ∂volume ≤
      ENNReal.ofReal (1024^2*(2:ℝ)^(m+1))*volume T := by
  simp_rw [cost,ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ toll_nonneg T i _)]
  rw [lintegral_finsetSum _ (fun i _ ↦ (measurable T i).ennreal_ofReal)]
  apply (Finset.sum_le_sum (s:=range (m+1)) (fun i _ ↦ toll_bound T i)).trans
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity),geometric]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _

@[expose] public def normalized (T : Set ℂ) (m : ℕ) (x : ℂ) :=
  (1/2:ℝ)^m*cost T m x

public lemma normalized_nonneg (T : Set ℂ) (m : ℕ) (x : ℂ) : 0 ≤ normalized T m x :=
  mul_nonneg (by positivity) (cost_nonneg _ _ _)

public theorem normalized_bound (T : Set ℂ) (m : ℕ) :
    ∫⁻ x, ENNReal.ofReal (normalized T m x) ∂volume ≤
      ENNReal.ofReal (1024^2*(2:ℝ))*volume T := by
  simp_rw [normalized,ENNReal.ofReal_mul (by positivity : 0 ≤ (1/2:ℝ)^m)]
  rw [lintegral_const_mul _ (cost_measurable T m).ennreal_ofReal]
  apply (mul_le_mul_right (cost_bound T m) _).trans
  rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),pow_succ (2:ℝ) m,
    show (1/2:ℝ)^m*(1024^2*(2^m*2))=1024^2*2 by rw [div_pow,one_pow];field_simp]
end Loss
end
end MandelbrotArea.Periods
