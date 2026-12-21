module

public import MandelbrotArea.SurgeryShadowAim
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
# Coverage from a boundary model on unbounded horizons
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

public theorem Aim.window (h : Aim c n i R B v) (u : c ∉ attracting) :
    ∃ V, Window c V n R B := by
  obtain ⟨z,l,r⟩ := h.root u
  obtain ⟨V,w,d⟩ := LocalSize.hit r
  refine ⟨V,h.2.1,(Nat.le_of_dvd (Nat.succ_pos i) d).trans h.1,?_,?_⟩
  · rw [w,dist_comm]
    exact mem_closedBall.mp l
  intro a m
  obtain ⟨X,D,G,E,H,_,f⟩ := h.2.2.2 a m
  exact H.price (f _ d)

public theorem Aim.component (h : Aim c n i R B v) (u : c ∉ attracting) (b : 0 ≤ B) :
    ∃ V : ↑components, period V ≤ n ∧ dist c (central V).val ≤ R/2 ∧
      score c V ≤ (2*B)^2 := by
  obtain ⟨V,H⟩ := h.window u
  exact ⟨V,H.period_le,H.inner,pow_le_pow_left₀
    (mul_nonneg dist_nonneg (jac_pos V).le) (H.price b) 2⟩

public theorem coverage (u : c ∉ attracting) (b : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ∃ i R v, Aim c n i R B v) : Ample c :=
  windows u b (h.mono fun _ ⟨_,R,_,T⟩ ↦ by
    obtain ⟨V,H⟩ := T.window u
    exact ⟨V,R,H⟩)
end Shadow

end
end MandelbrotArea.Periods.Surgery
