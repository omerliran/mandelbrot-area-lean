module

public import MandelbrotArea.SurgeryIntervalVanish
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
# Rotation at every level for interval witnesses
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


public lemma series (s : InfiniteReturns c) (v : Level c q U V)
    (b : ‖t‖ = 1) (h : t^q = 1) (n : ℕ) (F : Finset (ℕ × ℕ)) :
    (∑' j, multiplier c t j * discrepancy c n F j) =
    (sample c t F - response c t * shifted c F 0) / (Renorm.weights c n:ℂ) := by
  have h₀ : HasSum (multiplier c t) (response c t) :=
    (response_eq s v b h) ▸ (multiplier_sum s v b h).hasSum
  refine HasSum.tsum_eq (((identity s v b h F).sub (h₀.mul_right (shifted c F 0))).div_const
    (Renorm.weights c n:ℂ) |>.congr_fun ?_)
  intro i
  rw [discrepancy,← mul_sub,← mul_div_assoc]

public theorem transform_limit (s : InfiniteReturns c) (a : Witness c δ N S)
    (v : Level c q U V) (b : ‖t‖ = 1) (h : t^q = 1) :
    Tendsto (fun n ↦ (sample c t (S n) - response c t * shifted c (S n) 0) /
      (Renorm.weights c (N n):ℂ)) atTop (𝓝 0) := by
  simp_rw [← series s v b h]
  have F (i : ℕ) : Tendsto (fun n ↦ multiplier c t i * discrepancy c (N n) (S n) i)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (vanish s a i).const_mul (multiplier c t i)
  have G (n i : ℕ) : ‖multiplier c t i * discrepancy c (N n) (S n) i‖ ≤
      ‖multiplier c t i‖ * 2 := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bounded c (a.separate n) i) (norm_nonneg _)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    ((multiplier_sum s v b h).norm.mul_right 2) F (Eventually.of_forall G)
end Phase.Blocks

end
end MandelbrotArea.Periods.Susceptibility
