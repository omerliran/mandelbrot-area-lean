module

public import MandelbrotArea.SurgeryYoungCurvature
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
# Coverage from bounded variation and a uniform curvature bound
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

public lemma Variation.weaken (v : Variation J p n A) (h : A ≤ B) : Variation J p n B :=
  fun _ _ y z ↦ (v _ _ y z).trans h

/-- Both variations may stay bounded away from zero.
Only the maximum of the normalized parameter curvatures has to be small. -/
public theorem endpoint (a : 0 < p) (q : p < 2) (k : 0 ≤ A) (b : 1 ≤ B) :
    ∃ ε > 0, ∀ {c : ℂ}, InfiniteReturns c →
      (∃ᶠ n in atTop, ∃ R L, Target c n R L B ∧
        Variation (mainCost c R L) p n A ∧ Variation (extraCost c R L) p n A ∧
        ∀ i ≤ n, L^2*‖deriv (deriv (critical i)) c‖ ≤ ε*R*‖dyn c i‖) →
      Ample c := by
  let β := (2-p)/2
  have d : 0 < β := half_pos (sub_pos.mpr q)
  have e : p+β < 2 := by unfold β;linarith
  obtain ⟨η,o,h⟩ := variation_coverage (add_pos a d) e
    (show 0 ≤ (A^p⁻¹)^β*A by positivity) b
  let ε := (η/(A+1))^β⁻¹
  have v : 0 < ε := by unfold ε;positivity
  have u : ε^β*A ≤ η := by
    unfold ε
    rw [Real.rpow_inv_rpow (by positivity) d.ne',div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [o]
  refine ⟨ε,v,?_⟩
  intro c s g
  apply h s
  refine g.mono ?_
  rintro n ⟨R,L,T,x,y,H⟩
  have r := T.unit_pos
  have l := T.radius
  exact ⟨R,L,T,x.largeExponent (by intro i j;unfold mainCost;positivity) a d.le k,
    (y.raise (by intro i j;unfold extraCost;positivity) a d.le v.le (extra_small s r H)).weaken u⟩
end Young

end
end MandelbrotArea.Periods.Surgery
