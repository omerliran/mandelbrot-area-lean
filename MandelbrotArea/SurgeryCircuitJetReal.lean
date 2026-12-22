module

public import MandelbrotArea.SurgeryCircuitRatioCoverage
public import MandelbrotArea.SurgeryLogBound
public import MandelbrotArea.RadialSumQuadraticRealFourier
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
# Positive frequencies from a one-sided bound on the real part
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitJet
open Real (circleAverage)
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Measure the real part of a holomorphic function by an arbitrary positive
majorant of twice its positive part. The mean-zero hypothesis recovers the
negative part without estimating an inverse. -/
public theorem mode (h : AnalyticOnNhd ℂ f (ball 0 1)) (v : f 0 = 0)
    (a : 0 ≤ t) (p : t < 1) (l : 0 < j) (s : Continuous U)
    (b : ∀ z, ‖z‖ = 1 → 2*(f (t*z)).re ≤ U z ∧ 0 ≤ U z) :
    ‖coeff f j‖ * t^j ≤ 2*circleAverage U 0 1 := by
  let W := fun z : ℂ ↦ f (t*z)
  let u := fun z : ℂ ↦ (W z).re
  have y : AnalyticOnNhd ℂ W (closedBall 0 1) := scaled_analytic h a p
  have c := y.continuousOn.mono sphere_subset_closedBall
  have d : ContinuousOn u (sphere 0 1) := Complex.continuous_re.comp_continuousOn c
  have e : circleAverage u 0 1 = 0 := by
    change circleAverage (Complex.reCLM ∘ W) 0 1 = _
    rw [Complex.reCLM.circleAverage_comp_comm (c.circleIntegrable zero_le_one),unit_average y]
    simp [W,v]
  have r : ContinuousOn (fun z ↦ (W z+conj (W z))*conj (z^j)) (sphere 0 1) :=
    (c.add (Complex.continuous_conj.comp_continuousOn c)).mul (by fun_prop)
  have q : ContinuousOn (fun z ↦ (2:ℝ) • (U z-u z)) (sphere 0 1) :=
    by fun_prop
  rw [← Real.norm_of_nonneg a,← Complex.norm_real,← norm_pow,← norm_mul,
    inner_real_fourier h a p l]
  refine le_trans Real.norm_circleAverage_le_circleAverage_norm
    ((Real.circleAverage_mono (r.norm.circleIntegrable zero_le_one)
      (q.circleIntegrable zero_le_one) ?_).trans_eq ?_)
  · intro z m
    have k : ‖z‖ = 1 := by simpa using m
    obtain ⟨o,i⟩ := b z k
    change 2*(W z).re ≤ U z at o
    rw [norm_mul,Complex.add_conj,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,
      norm_pow,k,one_pow,mul_one,smul_eq_mul]
    unfold u
    exact abs_le.mpr ⟨by linarith only [i],by linarith only [o]⟩
  rw [Real.circleAverage_fun_smul,Real.circleAverage_fun_sub
    (s.continuousOn.circleIntegrable zero_le_one) (d.circleIntegrable zero_le_one),e,sub_zero,
      smul_eq_mul]
end CircuitJet

end
end MandelbrotArea.Periods.Surgery
