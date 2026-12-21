module

public import MandelbrotArea.SurgeryShadowLast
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
# A circle test without any prescribed period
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

public theorem last_window (p : 0 < R) (b : 1 ≤ B)
    (z : x ∈ closedBall c (R/2)) (g : critical n x = 0)
    (U : ∀ a ∈ sphere c R, ‖dyn a (n+1)‖ ≤ B) :
    ∃ V, Window c V (n+1) R B := by
  obtain ⟨V,w,d⟩ := LocalSize.hit g
  have A := Nat.le_of_dvd (Nat.succ_pos _) d
  refine ⟨V,p,A,?_,?_⟩
  · rw [w,dist_comm]
    exact mem_closedBall.mp z
  intro a m
  rw [Nat.mod_eq_zero_of_dvd d,tail_zero]
  have K : 1 ≤ (n+1)/period V := Nat.div_pos A (period_pos V)
  have J := pow_le_pow_right₀ b K
  rw [pow_one] at J
  exact (U _ m).trans J

public theorem Last.window (h : Last c n R B v) (u : c ∉ attracting) (b : 1 ≤ B) :
    ∃ V, Window c V (n+1) R B := by
  obtain ⟨z,d,f⟩ := h.root u
  apply last_window h.1 b d f
  intro a y
  obtain ⟨X,D,G,E,H,_,e⟩ := h.2.2 _ y
  exact le_of_mul_le_mul_right (H.exit.trans e) (norm_pos_iff.mpr (H.nonzero _ (Nat.zero_le _)))

public theorem last_coverage (u : c ∉ attracting) (b : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ∃ R v, Last c n R B v) : Ample c := by
  apply windows u b
  apply frequently_atTop.mpr
  intro m
  obtain ⟨n,l,R,v,H⟩ := frequently_atTop.mp h m
  obtain ⟨V,T⟩ := H.window u b
  exact ⟨n+1,by omega,V,R,T⟩
end Shadow

end
end MandelbrotArea.Periods.Surgery
