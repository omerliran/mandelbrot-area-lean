module

public import MandelbrotArea.SurgeryYoungTerminal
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
# Forcing a zero using only the last parameter velocity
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

public theorem Tube.root (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (p : 0 < L) (u : R*‖dyn c n‖ ≤ ‖critical n c‖)
    (h : L*‖deriv (critical n) c‖ = 4*‖critical n c‖) :
    ∃ z ∈ closedBall c (L/2), critical n z = 0 := by
  have g := norm_pos_iff.mpr (s.no_center n)
  apply Return.zero_of_comparison (G:=fun z ↦ (z-c)*deriv (critical n) c)
    (half_pos p) (critical_entire n) (by fun_prop)
    (mem_closedBall_self (half_pos p).le) (by simp)
  intro a m
  have d := mem_sphere.mp m
  have y := T.error s (d.trans_le (half_le_self p.le)) u
  have Y := norm_sub_norm_le (critical n a-(a-c)*deriv (critical n) c) (critical n c)
  rw [sub_sub,add_comm ((a-c)*deriv (critical n) c)] at Y
  rw [norm_mul (a-c),← dist_eq_norm a c,d]
  unfold Shadow.line at y
  linarith only [h,g,y,Y]

public theorem Tube.window (T : Tube c n R L ρ) (s : InfiniteReturns c)
    (p : 0 < L) (b : 1 ≤ B) (u : R*‖dyn c n‖ ≤ ‖critical n c‖)
    (h : L*‖deriv (critical n) c‖ = 4*‖critical n c‖)
    (e : ‖dyn c (n+1)‖ ≤ B) :
    ∃ V, Shadow.Window c V (n+1) L (12*B/ρ) := by
  obtain ⟨z,y,f⟩ := T.root s p u h
  have w : 1 ≤ 12*B/ρ := (le_div_iff₀ T.thickness).mpr (by linarith only [b,T.thin])
  apply Shadow.last_window p w y f
  intro a m
  have t := T.capped s (mem_sphere.mp m).le u h.le (Nat.zero_le n) (B:=B)
    (by rwa [show dyn c 0 = 1 from rfl,norm_one,mul_one])
  rwa [tail_zero] at t
end Young

end
end MandelbrotArea.Periods.Surgery
