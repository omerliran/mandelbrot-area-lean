module

public import MandelbrotArea.TraceTubeJacobian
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

/-!
# An area bound with a finite multiplicity factor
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

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

open MeasureTheory
open scoped ENNReal Classical
variable {S U : Set ℂ} {P : ℕ → Set ℂ} {Y : ℂ → ℝ≥0∞}

public lemma covered (a : ∀ z, AnalyticAt ℂ f z) (v : Valence f S n)
    (h : Sheets f S P) (u : MeasurableSet U) (k : MapsTo f S U) (m : ℕ) :
    (∑ i ∈ Finset.range m, volume (f '' P i)) ≤ (n:ℝ≥0∞) * volume U := by
  have B (w : ℂ) : (∑ i ∈ Finset.range m, (f '' P i).indicator (1:ℂ → ℝ≥0∞) w) ≤
      U.indicator (fun _ ↦ (n:ℝ≥0∞)) w := by
    by_cases l : w ∈ U
    · rw [indicator_of_mem l]
      simp only [Set.indicator,Pi.one_apply,Finset.sum_boole]
      apply Nat.cast_le.mpr
      exact overlap v h (w:=w) (fun _ t ↦ (Finset.mem_filter.mp t).2)
    rw [Finset.sum_eq_zero]
    · exact bot_le
    intro i _
    apply indicator_of_notMem
    rintro ⟨z,g,rfl⟩
    exact l (k (h.sub _ g))
  have M (i : ℕ) := sheet_image a (h.measurable i) (h.inj i)
  have J := lintegral_mono (μ:=volume) B
  rw [lintegral_finsetSum _ (f:=fun i ↦ (f '' P i).indicator (1:ℂ→ℝ≥0∞))
    (fun i _ ↦ measurable_one.indicator (M i)),lintegral_indicator u,setLIntegral_const] at J
  simpa only [lintegral_indicator_one (M _)] using J

public theorem area (a : ∀ z, AnalyticAt ℂ f z) (v : Valence f S n)
    (b : MeasurableSet S) (u : MeasurableSet U) (k : MapsTo f S U) :
    (∫⁻ z in S, jac (deriv f z)) ≤ (n:ℝ≥0∞) * volume U := by
  obtain ⟨P,h⟩ := sheets a b
  rw [sheet_sum a b h,ENNReal.tsum_eq_iSup_nat]
  exact iSup_le (covered a v h u k)
end Tube

end
end MandelbrotArea.Periods.Backward
