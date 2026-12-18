module

public import MandelbrotArea.RadialSumLogDisk
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax

/-!
# Schur recursion on the multiplier disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace LogMean

open Susceptibility
open TracePair (Node)
open TracePair.Arithmetic (count)

public structure Schur (m : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ m (ball 0 1)
  bound : ∀ w ∈ ball (0:ℂ) 1, ‖m w‖ ≤ 1

public lemma balance (x y a : ℂ) :
    ‖x-a*y‖^2-‖y-conj a*x‖^2 = (1-‖a‖^2)*(‖x‖^2-‖y‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

namespace Schur

public lemma an (h : Schur f) : AnalyticAt ℂ f 0 := h.diff.analyticAt (ball_mem_nhds _ one_pos)

public lemma boundary (h : Schur f) (t : 1 ≤ ‖f 0‖) :
    f =ᶠ[𝓝 0] const ℂ (f 0) := by
  have e := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected
    isOpen_ball h.diff (mem_ball_self one_pos) (fun w r ↦ (h.bound w r).trans t)
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with _ v
  exact e v

public lemma nonzero (h : Schur f) (t : ‖f 0‖ < 1) (r : w ∈ ball (0:ℂ) 1) :
    1-conj (f 0)*f w ≠ 0 := by
  have u : ‖conj (f 0)*f w‖ < 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) (h.bound w r)).trans_lt t
  exact sub_ne_zero.mpr (fun a ↦ by rw [← a,norm_one] at u; exact lt_irrefl _ u)

@[expose] public def change (f : ℂ → ℂ) (w : ℂ) :=
  (f w - f 0) / (1 - conj (f 0)*f w)

public lemma mobius (h : Schur f) (t : ‖f 0‖ < 1) : Schur (change f) := by
  constructor
  · exact (h.diff.fun_sub (differentiableOn_const _)).fun_div
      ((differentiableOn_const _).fun_sub ((differentiableOn_const _).fun_mul h.diff))
      (fun _ ↦ h.nonzero t)
  intro w r
  rw [change,norm_div,div_le_iff₀ (norm_pos_iff.mpr (h.nonzero t r)),one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have e := balance (f w) 1 (f 0)
  rw [mul_one,norm_one,one_pow] at e
  exact sub_nonpos.mp (e.trans_le (mul_nonpos_of_nonneg_of_nonpos
    (by nlinarith [norm_nonneg (f 0)]) (by nlinarith [h.bound w r,norm_nonneg (f w)])))

@[expose] public def nextTest (f : ℂ → ℂ) := dslope (change f) 0

public lemma next_schur (h : Schur f) (t : ‖f 0‖ < 1) : Schur (nextTest f) := by
  have e := h.mobius t
  constructor
  · exact (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).mpr e.diff
  intro w r
  have m : MapsTo (change f) (ball (0:ℂ) 1) (closedBall (change f 0) 1) := by
    rw [show change f 0 = 0 by simp [change]]
    intro z u
    exact mem_closedBall_zero_iff.mpr (e.bound z u)
  simpa only [nextTest,div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball e.diff m r

public theorem recurrence (h : Schur f) (t : ‖f 0‖ < 1) (g : ℂ → ℂ) :
    (fun w ↦ f w*g w + -(f 0)*g w) =ᶠ[𝓝 0]
      fun w ↦ w*(nextTest f w * (g w + -(conj (f 0))*(f w*g w))) := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w r
  have l := sub_smul_dslope (change f) 0 w
  rw [sub_zero,smul_eq_mul,show change f 0 = 0 by simp [change],sub_zero] at l
  rw [← mul_assoc,nextTest,l,change]
  have u := h.nonzero t r
  rw [show g w + -(conj (f 0))*(f w*g w) = (1-conj (f 0)*f w)*g w by ring,
    ← mul_assoc,div_mul_cancel₀ _ u]
  ring

end Schur

end LogMean

end
end MandelbrotArea.Periods.RadialSum
