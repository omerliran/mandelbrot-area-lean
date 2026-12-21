module

public import MandelbrotArea.TraceLooseAway
public import MandelbrotArea.TraceGreenLimit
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

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

import Ray.Misc.Complex
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A trapping disk persists in the two-variable space
-/

open Set Filter Metric MeasureTheory
open scoped ENNReal
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

namespace Tube
namespace Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- Points in the closure of pairs with nonzero escape rate.
Closures throughout are taken in both variables jointly. -/
@[expose] public def live : Set (ℂ × ℂ) := tsupport (uncurry Weak.green)

public lemma trap_zero (a : 0 < q) (v : (quad c)^[i] z ∈ closedBall w R)
    (m : MapsTo ((quad c)^[q]) (closedBall w R) (closedBall w R)) :
    Weak.green c z = 0 := by
  obtain ⟨B,h⟩ := (isCompact_closedBall w R).exists_bound_of_continuousOn
    (Weak.continuous_green.comp (continuous_const (y:=c) |>.prodMk continuous_id)).continuousOn
  by_contra e
  have d := norm_pos_iff.mpr e
  obtain ⟨k,g⟩ := pow_unbounded_of_one_lt (B/‖Weak.green c z‖) (by norm_num : (1:ℝ) < 2)
  have t : k ≤ q*k+i := by nlinarith
  have b := h _ (m.iterate k v)
  rw [← iterate_mul,← iterate_add_apply] at b
  change ‖Weak.green c ((quad c)^[q*k+i] z)‖ ≤ B at b
  rw [Weak.iterate_green,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(q*k+i))] at b
  exact (lt_of_lt_of_le g (pow_le_pow_right₀ (by norm_num) t)).not_ge
    ((le_div_iff₀ d).mpr b)

public theorem free (h : (c,z) ∈ live) : Free c z := by
  intro i q a w R r b u m
  obtain ⟨t,v,l⟩ := exists_between (max_lt b (mem_ball.mp u))
  let O : Set (ℂ × ℂ) := (fun p : ℂ × ℂ ↦ (quad p.1)^[q] p.2) ⁻¹' ball w t
  have W : ({c}:Set ℂ) ×ˢ closedBall w t ⊆ O := by
    rintro ⟨y,x⟩ ⟨e,d⟩
    obtain rfl : y = c := e
    exact closedBall_subset_ball (lt_of_le_of_lt (le_max_left _ _) v)
      (m (closedBall_subset_ball l d))
  obtain ⟨U,V,p,_,j,k,g⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall w t) (show IsOpen O from isOpen_ball.preimage (joint q)) W
  have B : (c,z) ∉ tsupport (uncurry Weak.green) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    have A : ∀ᶠ y : ℂ × ℂ in 𝓝 (c,z), y.1 ∈ U :=
      (p.preimage continuous_fst).mem_nhds (j (mem_singleton _))
    have D : ∀ᶠ y : ℂ × ℂ in 𝓝 (c,z), (quad y.1)^[i] y.2 ∈ ball w t :=
      (isOpen_ball.preimage (joint i)).mem_nhds
        (mem_ball.mpr ((le_max_right _ _).trans_lt v))
    filter_upwards [A,D] with y e f
    apply trap_zero a (ball_subset_closedBall f)
    exact fun x d ↦ ball_subset_closedBall (g (show (y.1,x) ∈ U ×ˢ V from ⟨e,k d⟩))
  exact B h
end Loose
end Tube

end
end MandelbrotArea.Periods.Backward
