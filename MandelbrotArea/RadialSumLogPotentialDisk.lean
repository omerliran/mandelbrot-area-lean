module

public import MandelbrotArea.RadialSumLogPotentialSchwarz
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
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Uniform control of the moving logarithms for exterior poles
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

namespace Post.Potential

@[expose] public def move (z : ℂ) (U : ↑components) (w : ℂ) :=
  if 1 < period U then shift z (central U).val (moved U w) else 0

@[expose] public def relative (z : ℂ) (U : ↑components) (w : ℂ) :=
  (z-moved U w)/(z-(central U).val)

public lemma close (h : legal z) (l : 2 ≤ ‖z‖) (t : 1 < period U) (b : w ∈ zone) :
    ‖relative z U w - 1‖ ≤ 1 / 2 := by
  have u := sub_ne_zero.mpr (h (central U))
  have e := exterior_change l (inner_angle t b) U
  rw [← charts t b] at e
  rw [relative,div_sub_one u,show z-moved U w-(z-(central U).val) =
    -(moved U w-(central U).val) by ring,norm_div,norm_neg,
    div_le_iff₀ (norm_pos_iff.mpr u)]
  linarith

public lemma plane (h : legal z) (l : 2 ≤ ‖z‖) (t : 1 < period U) (b : w ∈ zone) :
    relative z U w ∈ Complex.slitPlane := by
  have e := Complex.mem_slitPlane_of_norm_lt_one
    ((close h l t b).trans_lt (by norm_num : (1:ℝ)/2 < 1))
  simpa only [add_sub_cancel] using e

public theorem move_analytic (h : legal z) (l : 2 ≤ ‖z‖) (U : ↑components) :
    AnalyticOnNhd ℂ (move z U) zone := by
  intro w b
  unfold move
  split_ifs with t
  · exact ((analyticAt_const.fun_sub (moved_analytic _ _ b)).fun_div analyticAt_const
      (sub_ne_zero.mpr (h _))).clog (plane h l t b)
  exact analyticAt_const

public lemma move_bound (h : legal z) (l : 2 ≤ ‖z‖) (U : ↑components) (b : w ∈ zone) :
    ‖move z U w‖ ≤ 1 := by
  rw [move]
  split_ifs with t
  · have u := close h l t b
    have d := Complex.norm_log_one_add_half_le_self u
    rw [add_sub_cancel] at d
    exact d.trans (by linarith)
  simp

public theorem move_coeff_bound (h : legal z) (l : 2 ≤ ‖z‖) (U : ↑components) (n : ℕ) :
    ‖coeff (move z U) n‖ ≤ 32^n := by
  have e : closedBall (0:ℂ) (1/32) ⊆ zone := closedBall_subset_ball (by norm_num)
  have a := ((move_analytic h l U).differentiableOn.mono
    (closure_ball_subset_closedBall.trans e)).diffContOnCl
  have u := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0:ℝ) < 1/32 by norm_num) a (fun _ b ↦ move_bound h l U (e (sphere_subset_closedBall b)))
  rw [coeff,norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n)]
  rw [div_pow,one_pow,one_div,div_inv_eq_mul,mul_one,mul_comm] at u
  exact u

end Post.Potential

end LogMean

end
end MandelbrotArea.Periods.RadialSum
