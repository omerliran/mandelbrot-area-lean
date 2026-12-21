module

public import MandelbrotArea.SurgeryShadowModel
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
/-!
# Errors at every time and for displaced starting points
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Visits Renorm.Expansion Renorm.Envelope
namespace Shadow

variable {c x y z w v a b g d u : ℂ} {n i j k m q : ℕ}
  {r R t s L C P M B A ε δ σ : ℝ} {V : ↑components}
  {X Y Z G D E : ℕ → ℂ} {I : Finset ℕ}

public lemma Model.critical_bound (h : Model a n X D G E) (b : i ≤ n) :
    ‖critical i a-X i‖ ≤ ‖D i‖/64 := by
  let Y := fun l ↦ critical l a
  have U : Follows G E (error X D Y) 0 n := h.follows (by
    intro l _ _
    change critical (l+1) a = quad a (critical l a)
    rw [critical_eq,critical_eq,iterate_succ_apply'])
  have p : 0 < ‖D 0‖ := norm_pos_iff.mpr (h.nonzero _ (Nat.zero_le _))
  have u : ‖error X D Y 0‖ ≤ 1/1024 := by
    rw [error,norm_div,div_le_iff₀ p]
    change ‖a-X 0‖ ≤ _
    linarith only [h.initial]
  have F := tight h.bounds U u b
  rw [error,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero _ b))] at F
  change ‖critical i a-X i‖ ≤ _ at F
  linarith only [F]

public lemma Model.orbit_bound (h : Model a n X D G E) (l : j ≤ i) (b : i ≤ n)
    (p : dist z (critical j a) ≤ ‖D j‖/64) :
    ‖(quad a)^[i-j] z-X i‖ ≤ ‖D i‖/8 := by
  let Y := fun k ↦ (quad a)^[k-j] z
  have T : Follows G E (error X D Y) j n := h.follows (by
    intro k d _
    unfold Y
    rw [show k+1-j=k-j+1 by omega,iterate_succ_apply'])
  have W : ‖error X D Y j‖ ≤ 1/32 := by
    rw [error,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero _ (l.trans b)))]
    have A : Y j = z := by simp [Y]
    rw [A,← dist_eq_norm]
    have V := h.critical_bound (l.trans b)
    rw [← dist_eq_norm] at V
    linarith only [dist_triangle z (critical j a) (X j),V,p]
  have A := (follow h.bounds T W l b).1
  rw [error,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero _ b))] at A
  change ‖(quad a)^[i-j] z-X i‖ ≤ _ at A
  linarith only [A]
end Shadow

end
end MandelbrotArea.Periods.Surgery
