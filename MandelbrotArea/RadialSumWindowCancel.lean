module

public import MandelbrotArea.RadialSumWindowWeighted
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
# Cancellation at every single pair of Taylor indices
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

namespace Average
variable {A₀ B₁ : ℝ} {i₀ : ι}

namespace Windows
variable {F G : Finset ℕ} {u v₀ : ℕ → ℂ} {D₀ : Finset (ℕ × ℕ)}
variable {ξ : ↑components → ℂ}

public theorem assigned_cell (a : Scale s) (x : ℕ × ℕ) :
    HasSum (fun U ↦ before s U x) ((∑' U, pair x U)*
      (entry s x.1 x.2-(origin x.1 x.2:ℂ))) := by
  have A (U : ↑components) : HasSum (fun v ↦ incoming s (U,v) x)
      (pair x U*(entry s x.1 x.2-(origin x.1 x.2:ℂ))) := by
    refine ((entry_equation a _ _).mul_left (pair x U)).congr_fun ?_
    intro v
    rw [incoming,pair,mul_left_comm]
  have C : HasSum (fun e ↦ incoming s e x) ((∑' U, pair x U)*
      (entry s x.1 x.2-(origin x.1 x.2:ℂ))) := by
    apply (incoming_sum a x).hasSum_iff.mpr
    rw [(incoming_sum a x).tsum_prod]
    simp_rw [(A _).tsum_eq,tsum_mul_right]
  apply (Affine.distinct.hasSum_iff (f:=fun U ↦ before s U x) ?_).mp
  · apply C.congr_fun
    intro e
    rw [comp_apply,before,Affine.distinct.extend_apply]
  · intro U m
    rw [before,Function.extend_apply' _ _ _ m]
    rfl

/-- At each pair of indices separately, summing over all parents
and children removes every nonempty path in the disk model. -/
public theorem cancel (a : Scale s) (x : ℕ × ℕ) :
    HasSum (fun U ↦ delta s U x) ((∑' U, pair x U)*(origin x.1 x.2:ℂ)) := by
  have H := ((pair_sum x).hasSum.mul_right (entry s x.1 x.2)).sub (assigned_cell a x)
  rw [← mul_sub,sub_sub_cancel] at H
  exact H

public theorem vanish (a : Scale s) (d : i ≠ j) :
    HasSum (fun U ↦ delta s U (i,j)) 0 := by
  simpa only [origin,ite_eq_right d,Complex.ofReal_zero,mul_zero] using cancel a (i,j)

public theorem diagonal_cell (a : Scale s) (i : ℕ) :
    HasSum (fun U ↦ delta s U (i,i))
      ((∑' U, π * ‖modes U i‖^2/(i+1:ℝ) : ℝ):ℂ) := by
  have H : (∑' U, pair (i,i) U)*(origin i i:ℂ) =
      ((∑' U, π * ‖modes U i‖^2/(i+1:ℝ) : ℝ):ℂ) := by
    rw [← tsum_mul_right,Complex.ofReal_tsum]
    apply tsum_congr
    intro U
    simp only [pair,Complex.mul_conj,Complex.normSq_eq_norm_sq,origin,ite_true,
      Complex.ofReal_mul,Complex.ofReal_div]
    ring
  rw [← H]
  exact cancel a _
end Windows

end Average
end Fold
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
