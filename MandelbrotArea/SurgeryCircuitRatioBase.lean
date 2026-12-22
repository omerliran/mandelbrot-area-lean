module

public import MandelbrotArea.SurgeryAccessDisk
public import MandelbrotArea.RepeatQuotient
public import MandelbrotArea.SurgeryCopiesScore
public import MandelbrotArea.SurgeryTurnStrict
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
# An entire product measuring the difference between returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace CircuitRatio
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- Product of the sums at two times separated by r iterations. -/
@[expose] public def bridge (r : ℕ) : ℕ → ℂ → ℂ
  | 0 => fun _ ↦ 1
  | i+1 => fun c ↦ (critical (r+i) c + critical i c) * bridge r i c

public lemma analytic (r i : ℕ) (c : ℂ) : AnalyticAt ℂ (bridge r i) c := by
  induction i with
  | zero => exact analyticAt_const
  | succ i ih =>
    exact (((critical_entire _).analyticAt _).add ((critical_entire _).analyticAt _)).mul ih

public theorem factor (r q : ℕ) (c : ℂ) :
    critical (r+q) c - critical q c = (critical r c-c) * bridge r q c := by
  induction q with
  | zero => simp [critical,bridge]
  | succ q ih =>
    rw [← Nat.add_assoc,bridge,mul_left_comm,← ih]
    change ((critical (r+q) c)^2 + c) - ((critical q c)^2 + c) = _
    ring

public lemma one_step (n : ℕ) (c : ℂ) :
    critical (n+1) c = critical n c ^ 2 + c := rfl

/-- The factorization for three positive times involves only values of the orbit. -/
public theorem squares (n q : ℕ) (c : ℂ) :
    critical (n+1+q) c ^ 2 - critical q c ^ 2 =
      critical n c ^ 2 * bridge (n+1) (q+1) c := by
  have d := factor (n+1) (q+1) c
  rw [← Nat.add_assoc,one_step,one_step q,one_step n] at d
  linear_combination d
end CircuitRatio

end
end MandelbrotArea.Periods.Surgery
