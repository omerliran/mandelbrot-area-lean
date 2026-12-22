module

public import MandelbrotArea.SurgeryIsolatedSums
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
# A simultaneous return test with unknown exact period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace Isolated
open MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
/-- The orbit and all polynomial computations have the same final time n+1. -/
@[expose] public def Trial (x : ℂ) (R : ℝ) (n : ℕ) :=
  (critical n x = 0 ∨ LocalSize.passes x n R) ∧ Low x (n+1) R

public lemma Trial.root (b : Trial x R n) (p : 0 < R) :
    ∃ a ∈ ball x R, critical n a = 0 := by
  by_cases v : critical n x = 0
  · exact ⟨x,mem_ball_self p,v⟩
  · exact ((LocalSize.passes_iff v R).mp (b.1.resolve_left v)).sound v p

public theorem Trial.component (b : Trial x R n) (p : 0 < R) :
    ∃ H : ↑components, period H ∣ n+1 ∧ dist x (central H).val < R ∧ R*jac H ≤ 86 := by
  obtain ⟨a,t,h⟩ := b.root p
  obtain ⟨H,rfl,v⟩ := LocalSize.hit h
  have j := jac_pos H
  have d : dist x (central H).val < R := (dist_comm ..).trans_lt (mem_ball.mp t)
  have m := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) v) (period_pos H)
  have w := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 128)
    (show 1 ≤ (n+1)/period H from m)
  rw [pow_one] at w
  have q := LocalSize.multiple_bound (Nat.succ_pos n) v
    (ball_subset_ball (show R ≤ 2*R by linarith) t) (by norm_num : (0:ℝ) ≤ 128)
    (fun _ s ↦ (b.2.sphere s).trans w)
  refine ⟨H,v,d,le_of_mul_le_mul_left ?_ p⟩
  have r := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg d.le 2) j.le
  linarith
end Isolated

end
end MandelbrotArea.Periods.Surgery
