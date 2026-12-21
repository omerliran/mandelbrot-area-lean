module

public import MandelbrotArea.TraceWeakLevels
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

public import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Ray.Multibrot.Potential
import Ray.Multibrot.Basic
import Ray.Dynamics.Potential
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform logarithmic truncation error for every continuous target
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Weak
open scoped Classical
variable {S U : Set ℂ} {K : Set (ℂ × ℂ)} {ν : Measure (ℂ × ℂ)}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

variable {μ : Space}

@[expose] public def zone : Set (ℂ × ℂ) := {p | p.1 ∈ outside}

public lemma zone_open : IsOpen zone := open_outside.preimage continuous_fst

@[expose] public def bill (h : ℕ) :=
  ENNReal.ofReal (8192*(2:ℝ)^h) * (2 * (ENNReal.ofReal (envelope h)*NNReal.pi ^ 2))

@[expose] public def remainder (h : ℕ) := ∑' j : ℕ, bill (j+h)

public lemma tail_zero : Tendsto remainder atTop (𝓝 0) := by
  apply ENNReal.tendsto_sum_nat_add bill
  have E : ∀ i, bill i =
      ENNReal.ofReal ((2:ℝ)^i * envelope i) * (16384*(NNReal.pi:ℝ≥0∞)^2) := by
    intro i
    rw [bill,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat]
    ring
  simp_rw [E,ENNReal.tsum_mul_right]
  exact ENNReal.mul_ne_top summable.tsum_ofReal_ne_top (by finiteness)

@[expose] public def fee (f : ℂ → ℂ) (j : ℕ) :=
  (near outside f (radius j)).indicator
    (fun _ ↦ ENNReal.ofReal (8192*(2:ℝ)^j))

public theorem fees (H : Limit μ) (v : Continuous f) (y : 0 < h) :
    (∫⁻ x, ∑' k : ℕ, fee f (k+h) x ∂(μ : Measure (ℂ × ℂ))) ≤ remainder h := by
  have B (j : ℕ) := (open_tube v (radius j)).measurableSet
  have G (k : ℕ) : Measurable (fee f (k+h)) := measurable_const.indicator (B _)
  rw [lintegral_tsum (f:=fun k ↦ fee f (k+h)) (fun k ↦ (G k).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro k
  rw [fee,lintegral_indicator_const (B _),bill]
  exact mul_le_mul_right (estimate H v (show 0 < k+h by omega)) _

@[expose] public def gap (f : ℂ → ℂ) (x : ℂ × ℂ) := dist x.2 (f x.1)

public theorem truncate (H : Limit μ) (v : Continuous f) (y : 0 < h) :
    (∫⁻ x in zone, ENNReal.ofReal |Real.log (gap f x) -
      Real.log (max (radius h) (gap f x))| ∂(μ : Measure (ℂ × ℂ))) ≤ remainder h := by
  refine le_trans ?_ (fees H v y)
  rw [← lintegral_indicator zone_open.measurableSet]
  apply lintegral_mono
  intro x
  by_cases p : x ∈ zone
  · rw [indicator_of_mem p]
    rcases lt_or_ge (gap f x) (radius h) with q|q
    · obtain ⟨j,l,X,Y⟩ := charge_level dist_nonneg q
      refine le_trans ?_ (ENNReal.le_tsum (f:=fun k ↦ fee f (k+h) x) (j-h))
      rw [Nat.sub_add_cancel l,fee,indicator_of_mem (show x ∈ near outside f (radius j)
        from ⟨p,X⟩)]
      exact ENNReal.ofReal_le_ofReal Y
    simp [max_eq_right q]
  rw [indicator_of_notMem p]
  exact bot_le
end Weak
end Tube

end
end MandelbrotArea.Periods.Backward
