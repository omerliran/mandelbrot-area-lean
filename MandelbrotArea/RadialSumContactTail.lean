module

public import MandelbrotArea.RadialSumContactChart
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
# All Taylor remainders at direct satellite contacts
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

namespace Prefix
variable {u : ℝ}

@[expose] public def remainder (V : ↑components) (n : ℕ) :=
  (∑ i ∈ Finset.range (n+1), coeff (extended V) i) - extended V 1

public lemma remainder_eq (V : ↑components) (n : ℕ) :
    cumulative (offset V) n = remainder V n := by
  have v : AnalyticAt ℂ (extended V) 0 := at_circle _ (by simp)
  unfold cumulative offset remainder
  simp_rw [coefficient_sub v (analyticAt_const (v:=extended V 1))]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_range_succ']
  simp [coeff,iteratedDeriv_const]

/-- Simultaneous control of errors in all Taylor truncations at the
common contact value. No Taylor degree cutoff scales with the order. -/
public theorem remainders (a : High.Ready U Q δ M) (l : Q ≤ (orderOf v.val:ℝ)) :
    Summable (fun j ↦ ‖remainder (target (U,v)) j‖^2) ∧
    (∑' j, ‖remainder (target (U,v)) j‖^2) ≤
      (2*M)^2*Renorm.Packing.constant*period U/2*discount 3 v := by
  have y : AnalyticOnNhd ℂ (offset (target (U,v))) (ball 0 1) :=
    fun _ h ↦ (at_circle _ (mem_ball_zero_iff.mp h).le).sub analyticAt_const
  simpa only [remainder_eq] using transfer (U,v) y (fun _ h ↦ motion a l h)

/-- The logarithmic error sum includes every order greater than one. -/
public theorem log_family (U : ↑components) :
    Summable (fun x : Turn × ℕ ↦ ‖cumulative (height (U,x.1)) x.2‖^2) ∧
    (∑' x : Turn × ℕ, ‖cumulative (height (U,x.1)) x.2‖^2) ≤
      Renorm.Packing.constant*period U/2*mass 3 := by
  have h := (discount_sum (show 3 ≤ 3 by decide)).mul_left (Renorm.Packing.constant*period U/2)
  have p (v : Turn) := (logarithm (U,v)).2
  have u := Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg (fun _ ↦ sq_nonneg _)) p h.summable
  have y : Summable (fun x : Turn × ℕ ↦ ‖cumulative (height (U,x.1)) x.2‖^2) :=
    (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr
      ⟨fun v ↦ (logarithm (U,v)).1,u⟩
  exact ⟨y,y.tsum_prod.trans_le ((u.tsum_le_tsum p h.summable).trans_eq h.tsum_eq)⟩

end Prefix
end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
