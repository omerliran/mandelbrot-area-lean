module

public import MandelbrotArea.SurgeryMeanReturnCost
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
# A test over all candidate periods with one multiple per period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery
noncomputable section
open Renorm Renorm.Visits Renorm.Contraction Renorm.Contraction.Carve
open MandelbrotArea.Univalent

namespace MeanReturn
open Real (circleAverage)
open CircuitJet
open JetCut
open scoped Classical
open CircuitRatio Univalent.Cut RadialSum.Affine.Quadratic
open scoped ComplexConjugate
variable {U V₀ : ℂ → ℝ} {ρ σ t : ℝ}
variable {c x z y w a u v : ℂ} {n i j k l m q p r : ℕ} {R B A δ ε C L K d s : ℝ}
  {f g F : ℂ → ℂ} {V H : ↑components}
public lemma locate (z : dyn a n = 0) :
    ∃ H : ↑components, (central H).val = a ∧ period H ≤ n := by
  induction n with
  | zero => exact (one_ne_zero (α:=ℂ) z).elim
  | succ n h =>
    rw [dyn_succ] at z
    rcases mul_eq_zero.mp z with w|w
    · obtain ⟨H,rfl,v⟩ := LocalSize.hit ((mul_eq_zero.mp w).resolve_left two_ne_zero)
      exact ⟨H,rfl,Nat.le_of_dvd (Nat.succ_pos _) v⟩
    · obtain ⟨H,rfl,v⟩ := h w
      exact ⟨H,rfl,v.trans (Nat.le_succ n)⟩

/-- Each possible period needs only one multiple. Different periods may use
different multipliers. All integrals are over the same doubled disk. -/
@[expose] public def Budget (x : ℂ) (R : ℝ) (n : ℕ) (K : ℝ) :=
  ∀ q : ℕ, 0 < q → q ≤ n → ∃ k : ℕ, 0 < k ∧
    (∫ z in ball x (2*R), expense (q*k) z) ≤ R^2*π*(k:ℝ)*K

public theorem score_of_zero (p : 0 < R) (d : dist c x ≤ B * R)
    (b : Budget x R n K) (z : dyn a n = 0) (w : dist a x ≤ R) :
    ∃ H : ↑components, (central H).val = a ∧
      score c H ≤ ((B+1)*Real.exp (K+1/2))^2 := by
  obtain ⟨H,rfl,v⟩ := locate z
  obtain ⟨k,u,s⟩ := b (period H) (period_pos H) v
  rw [dist_comm] at w
  refine ⟨H,rfl,score_bound H p u ?_ ((price H p k w).trans s)⟩
  linarith [dist_triangle c x (central H).val]
end MeanReturn

end
end MandelbrotArea.Periods.Surgery
