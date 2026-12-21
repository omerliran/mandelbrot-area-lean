module

public import MandelbrotArea.SurgeryIntervalWitness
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
# Vanishing cost of any fixed shift for a sequence of witnesses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section

open Renorm Surgery.RootFloor.Diffuse ReturnJet.Reciprocal.Translation

namespace Phase.Blocks

open Surgery.FlightPressure.Chart.Plane.Exchange.Duration.Ordered.Flatness.Mass.Clear.Response
open Intervals

variable {c t x y z w : ℂ} {n i j k m p q : ℕ}
  {r R A C B ε δ : ℝ} {a b u d : ℕ → ℂ}
  {U V : Set ℂ} {F : Finset (ℕ × ℕ)} {M : ℝ} {l : ℕ × ℕ}
  {N : ℕ → ℕ} {S : ℕ → Finset (ℕ × ℕ)}


@[expose] public def discrepancy (c : ℂ) (n : ℕ) (F : Finset (ℕ × ℕ)) (i : ℕ) :=
  (shifted c F i - shifted c F 0) / (Renorm.weights c n:ℂ)

public lemma bounded (c : ℂ) (h : Separate (n+1) F) (i : ℕ) :
    ‖discrepancy c n F i‖ ≤ 2 := by
  have u := weights_pos c n
  rw [discrepancy,norm_div,Complex.norm_real,Real.norm_of_nonneg u.le,div_le_iff₀ u,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (shifted_le c h i) (shifted_le c h 0))

public lemma vanish (s : InfiniteReturns c) (a : Witness c δ N S) (i : ℕ) :
    Tendsto (fun n ↦ discrepancy c (N n) (S n) i) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ norm_nonneg _) _ (show Tendsto
    (fun n ↦ 5^i * ((∑ l ∈ S n, ends c l) / Renorm.weights c (N n))) atTop (𝓝 0)
      from by simpa only [mul_zero] using a.small.const_mul ((5:ℝ)^i))
  intro n
  rw [discrepancy,norm_div,Complex.norm_real,Real.norm_of_nonneg (weights_pos ..).le,
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (move s _ _) (weights_pos ..).le
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
