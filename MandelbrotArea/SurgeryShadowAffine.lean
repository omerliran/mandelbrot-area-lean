module

public import MandelbrotArea.SurgeryShadowDirection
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
# Coverage using products along the first parameter approximation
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
variable {F : ℂ → ℂ}

/-- D in the test is the explicit product based on the affine model.
Only its initial scalar d is freely chosen. -/
@[expose] public def AffineAt (c a : ℂ) (n : ℕ) (B : ℝ) : Prop :=
  ∃ d : ℂ, let D := frame (line c a) d; (∀ i ≤ n, D i ≠ 0) ∧ Bounds (coefficient D) (remainder c a D) n ∧
    ‖D n‖ ≤ 64*‖critical n c‖ ∧
    192*‖critical n c‖*‖D n‖ ≤ B*‖d‖

@[expose] public def Affine (c : ℂ) (n : ℕ) (R B : ℝ) : Prop :=
  0 < R ∧ R*‖deriv (critical n) c‖ = 4*‖critical n c‖ ∧
    ∀ a ∈ sphere c R, AffineAt c a n B

public theorem Affine.last (h : Affine c n R B) (s : c ∉ attracting) :
    Last c n R B (axis (deriv (critical n) c)) := by
  obtain ⟨p,b,U⟩ := h
  have f : deriv (critical n) c ≠ 0 := by
    intro w
    rw [w,norm_zero,mul_zero] at b
    linarith only [b,norm_pos_iff.mpr (Distortion.noncentral s n)]
  refine ⟨p,axis_unit f,?_⟩
  intro a y
  obtain ⟨d,m⟩ := U a y
  let D := frame (line c a) d
  obtain ⟨e,u,k,g⟩ := m
  have L := line_model (D:=D) e (fun _ _ ↦ rfl) u
  refine ⟨_,_,_,_,L,?_,?_⟩
  · rw [line_project p y f,b]
    linarith only [k]
  change 32*(‖line c a n‖+‖D n‖/64)*‖D n‖ ≤ B*‖d‖
  have t : ‖line c a n‖+‖D n‖/64 ≤ 6*‖critical n c‖ := by
    change ‖D n‖ ≤ _ at k
    linarith only [k,line_cap y b]
  change 192*‖critical n c‖*‖D n‖ ≤ B*‖d‖ at g
  linarith only [g,mul_le_mul_of_nonneg_right t (norm_nonneg (D n))]

public theorem affine_coverage (u : c ∉ attracting) (b : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ∃ R, Affine c n R B) : Ample c :=
  last_coverage u b (h.mono fun _ ⟨R,r⟩ ↦ ⟨R,_,r.last u⟩)
end Shadow

end
end MandelbrotArea.Periods.Surgery
