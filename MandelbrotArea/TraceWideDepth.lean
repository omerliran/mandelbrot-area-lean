module

public import MandelbrotArea.TraceLooseGlobal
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
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Room for a slow exponential loss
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
namespace Wide
open Loose
open scoped Classical
variable {L A δ θ ρ : ℝ}

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l h q N : ℕ}
  {R r d a b s t : ℝ}

/-- Choose the growth allowance only once for all dyadic depths. -/
public lemma growth : ∃ L : ℝ, 1 < L ∧ L^1024 < 2 := by
  have y : ∀ᶠ L : ℝ in 𝓝[>] 1, L^1024 < 2 :=
    mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds (isOpen_lt
      (show Continuous (fun L : ℝ ↦ L^1024) from continuous_id.pow 1024)
      (continuous_const (y:=(2:ℝ))))
      (show (1:ℝ)^1024 < 2 by rw [one_pow];norm_num))
  have p : ∀ᶠ L : ℝ in 𝓝[>] 1, 1 < L := self_mem_nhdsWithin
  exact (p.and y).exists

public lemma room (A : ℝ) : ∀ᶠ h : ℕ in atTop, A < budget (depth h) := by
  obtain ⟨n,k⟩ := exists_nat_gt A
  filter_upwards [eventually_ge_atTop n] with h e
  apply k.trans_le
  apply le_trans _ (budget_mono (show n ≤ depth h by unfold depth; omega))
  have a : 1 ≤ (n:ℝ)+1 := by simp
  have v := pow_le_pow_right₀ a (show 1 ≤ 4 by decide)
  rw [pow_one] at v
  unfold budget
  linarith only [v,a]

/-- A clearance through exponent 120 leaves room for the slow
exponential loss as well as a strict inequality. -/
public theorem prefix_loss : ∀ᶠ h : ℕ in atTop, ∀ {c z : ℂ} {m : ℕ}, Free c z →
    ‖c‖ ≤ 3 → Confined c z (depth h) → m ≤ depth h →
    Clear c z m ((scale h)^120) → 1 < loss h 256 * ‖mulAt c z m‖ := by
  obtain ⟨L,a,y⟩ := growth
  obtain ⟨C,k,H⟩ := Loose.derivative a
  filter_upwards [room C] with h v
  intro c z m s e g u b
  have t := scale_pos h
  have B := H s e (g.shorten u) (pow_pos t _) (pow_le_one₀ t.le (scale_le h)) b
  have d := Loose.nonzero (pow_pos t _) b
  have p : L^m ≤ 2^h := by
    refine (pow_le_pow_right₀ a.le u).trans ?_
    rw [depth,pow_mul]
    exact pow_le_pow_left₀ (by have := one_pos.trans a;positivity) y.le _
  have E := B.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right p d.le) (one_pos.trans_le k).le)
  rw [← pow_mul,← mul_assoc, mul_comm C, mul_assoc] at E
  have w : 2^h * scale h = 1 := mul_inv_cancel₀ (by positivity)
  rw [loss,div_mul_eq_mul_div,one_lt_div (pow_pos t _)]
  refine lt_of_le_of_lt (pow_le_pow_of_le_one t.le (scale_le h)
    (by decide : 120*2+1 ≤ 256)) ?_
  rw [pow_succ]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right E t.le)
  rw [mul_right_comm (_^h),w,one_mul]
  exact mul_lt_mul_of_pos_right v d
end Wide
end Tube

end
end MandelbrotArea.Periods.Backward
