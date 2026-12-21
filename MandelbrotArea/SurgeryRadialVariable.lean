module

public import MandelbrotArea.SurgeryRadialEquivalence
public import MandelbrotArea.SurgeryRadialCost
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
# Coverage with unbounded distortion and its necessary obstruction
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

/-- Variable distortion and no common straightening family required. -/
public theorem variable_coverage (g : ℕ → ℂ ≃ₜ ℂ) (D : ℕ → ℝ)
    (v : Injective fun j ↦ g j 0) (s : ∀ j, Mark c (g j))
    (t : ∀ j, Limit (D j) (g j))
    (u : ∀ j, price * D j ≤ B + Real.log ((j:ℝ)+1)) : Ample c := by
  choose W w a using fun j ↦ (s j).score (t j)
  have b : Injective W := by
    intro i j e
    exact v ((w i).symm.trans (e ▸ w j))
  refine ample_of_scores W b (show 0 < 4*Real.exp B by positivity) (fun j ↦ ?_)
  obtain ⟨_,d,_⟩ := t j
  exact (a j).trans (price_bound (d 0).nonneg (by positivity) (u j))

public theorem unbounded (e : ¬ Ample c) (a : c ∉ centers) (K : ℝ) :
    ∀ᶠ V : ↑components in cofinite, ∀ H : ℂ ≃ₜ ℂ, Mark c H →
      H 0 = (central V).val → ∀ B, Limit B H → K < B := by
  filter_upwards [((escape a).mp (fun s ↦ e (s.ample a))).eventually
    (eventually_gt_atTop (4*Real.exp (price*K)))] with V h H d z B t
  obtain ⟨W,g,l⟩ := d.score t
  have w : W = V := by rw [← central_spec W,← central_spec V,Subtype.ext (g.trans z)]
  subst W
  obtain ⟨_,u,_⟩ := t
  exact lt_of_not_ge fun m ↦ h.not_ge (l.trans ((factor_sq (u 0).nonneg).trans
    (mul_le_mul_of_nonneg_left (Real.exp_monotone (mul_le_mul_of_nonneg_left m price_pos.le))
      (by norm_num))))
end Copies
end
end MandelbrotArea.Periods.Surgery
