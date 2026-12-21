module

public import MandelbrotArea.SurgeryYoungPower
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

/-!
# Coverage by variation of three signed orbit sums
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Young

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}
variable {F : ℂ → ℂ}
variable {η τ H K T μ α β ρ : ℝ}
variable {A₁ : ℕ → ℂ → ℂ} {J : ℕ → ℕ → ℝ}

open Punctures.Contacts

variable {U : ℕ → ℝ} {p : ℝ}

@[expose] public def mainCost (c : ℂ) (R L : ℝ) (i j : ℕ) :=
  2*(R*‖firstSum c j-firstSum c i‖)+L*‖secondSum c j-secondSum c i‖

@[expose] public def extraCost (c : ℂ) (R L : ℝ) (i j : ℕ) :=
  (L^2/R)*‖thirdSum c j-thirdSum c i‖

public theorem test (a : 0 < p) (u : 0 < δ) (r : 0 < R) (e : 0 < L)
    (w : Variation (mainCost c R L) p n A)
    (v : Variation (extraCost c R L) p n (δ^p)) :
    Test c n R L ((A+1)^p⁻¹) ((1/2)^p⁻¹) δ := by
  obtain ⟨U,y,h⟩ := power_pace (by intro i j;unfold mainCost;positivity)
    (by intro i j;unfold extraCost;positivity) a u w v
  have H (i j) (x : i ≤ j) (t : j ≤ n) := (h i j x t).1
  have P := (inv_pos.mpr a).le
  exact ⟨_,pace_gauge H P,Real.rpow_le_rpow
    (sub_nonneg.mpr (H 0 n (Nat.zero_le _) le_rfl)) y P,
    fun i j x t ↦ (h i j x t).2.1,fun i j x t ↦ (h i j x t).2.2⟩

public theorem variation_coverage (a : 0 < p) (q : p < 2) (k : 0 ≤ A) (b : 1 ≤ B) :
    ∃ ε > 0, ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ n in atTop, ∃ R L, Target c n R L B ∧
        Variation (mainCost c R L) p n A ∧ Variation (extraCost c R L) p n ε) →
      Ample c := by
  have Q := pace_exponent (show (1:ℝ)/2 < p⁻¹ by
    rw [one_div,inv_lt_inv₀ (by norm_num) a];exact q)
  obtain ⟨δ,d,h⟩ := coverage (show 0 ≤ (A+1)^p⁻¹ by positivity)
    (by positivity) Q b
  refine ⟨δ^p,Real.rpow_pos_of_pos d _,?_⟩
  intro c s g
  apply h s
  refine g.mono ?_
  rintro n ⟨R,L,T,x,y⟩
  exact ⟨R,L,T,test a d T.unit_pos T.radius x y⟩
end Young

end
end MandelbrotArea.Periods.Surgery
