module

public import MandelbrotArea.SurgeryShadowWindow
public import MandelbrotArea.SurgeryAccessDisk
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
# Unbounded times force infinitely many distinct components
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

public lemma unrepeatable (u : c ∉ attracting) (V : ↑components) (b : 1 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ¬∃ R, Window c V n R B := by
  let d := dist c (central V).val
  have p : 0 < d := center_dist_pos u V
  filter_upwards [frontier_escape b p (period V)] with n t
  rintro ⟨R,H⟩
  have y : (central V).val ∈ closedBall c d := mem_closedBall.mpr (dist_comm _ _).le
  obtain ⟨x,l,e⟩ := crosses u (convex_closedBall c d).isPreconnected y
    (mem_closedBall_self p.le)
  obtain ⟨z,m,k⟩ := t x e
  have A : z ∈ closedBall c R := by
    have a : d ≤ R/2 := H.inner
    exact mem_closedBall.mpr (by
      linarith only [dist_triangle z x c,mem_ball.mp m,mem_closedBall.mp l,a])
  exact (k _ (Nat.mod_lt n (period_pos V))).not_ge
    ((H.disk A).trans (pow_le_pow_right₀ b (Nat.div_le_self _ _)))

public theorem windows (u : c ∉ attracting) (b : 1 ≤ B)
    (h : ∃ᶠ n in atTop, ∃ V R, Window c V n R B) : Ample c := by
  have p := one_pos.trans_le b
  apply infinite_scores (c:=c) (show 0 < (2*B)^2 by positivity)
  intro t
  obtain ⟨n,⟨V,R,v⟩,y⟩ := (h.and_eventually
    ((t.eventually_all (p:=fun V n ↦ ¬∃ R, Window c V n R B)).mpr
      (fun V _ ↦ unrepeatable u V b))).exists
  exact y V (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le)
    (v.price p.le) 2) ⟨R,v⟩
end Shadow

end
end MandelbrotArea.Periods.Surgery
