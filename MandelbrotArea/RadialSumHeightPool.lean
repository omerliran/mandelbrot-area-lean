module

public import MandelbrotArea.RadialSumHeightArea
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

/-!
# Summing excursions over turns of arbitrarily varying parent periods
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

/-- The base component can depend on the turn, without restriction on
its period. Each term is area in its own child multiplier coordinate. -/
public theorem pooled_area (F : Turn → ↑components) (u : 0 < s) :
    Summable (fun v : Turn ↦ volume.real (excursion (F v,v) s)) ∧
    (∑' v : Turn, volume.real (excursion (F v,v) s)) ≤ 32*π/s^2*mass 4 := by
  have h := (discount_sum (show 3 ≤ 4 by decide)).mul_left (32*π/s^2)
  have b (v : Turn) : volume.real (excursion (F v,v) s) ≤ 32*π/s^2*discount 4 v := by
    have y := area_bound (F v,v) u
    rw [ratio_power] at y
    exact y
  have y := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) b h.summable
  exact ⟨y,(y.tsum_le_tsum b h.summable).trans_eq h.tsum_eq⟩

/-- A threshold tending to zero, with the same uniformity. -/
public theorem shrinking_area (F : Turn → ↑components) (u : 0 < s) :
    Summable (fun v : Turn ↦ volume.real (excursion (F v,v) (s/√(orderOf v.val:ℝ)))) ∧
    (∑' v : Turn, volume.real (excursion (F v,v) (s/√(orderOf v.val:ℝ)))) ≤
      32*π/s^2*mass 3 := by
  have h := (discount_sum (show 3 ≤ 3 by decide)).mul_left (32*π/s^2)
  have b (v : Turn) : volume.real (excursion (F v,v) (s/√(orderOf v.val:ℝ))) ≤
      32*π/s^2*discount 3 v := by
    have p : 0 < orderOf v.val := zero_lt_one.trans v.property
    apply (area_bound (F v,v) (s:=s/√(orderOf v.val:ℝ)) (by positivity)).trans_eq
    rw [ratio_power,div_pow,Real.sq_sqrt (by positivity)]
    change 32*π/(s^2/(orderOf v.val:ℝ))*(1/(orderOf v.val:ℝ)^4) =
      32*π/s^2*(1/(orderOf v.val:ℝ)^3)
    field_simp
  have y := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) b h.summable
  exact ⟨y,(y.tsum_le_tsum b h.summable).trans_eq h.tsum_eq⟩

end Spread
end Reciprocal
end Quadratic
end Affine

end
end MandelbrotArea.Periods.RadialSum
