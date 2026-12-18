module

public import MandelbrotArea.RadialSumDiskOrder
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

/-!
# All orders of the first closed trace as powers of the small multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Disk

open Susceptibility Rotation Forward Transfer Deform
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ} {r s : ℕ}

variable (M : Motion n)

public lemma local_zero (e : 0 < m) (v : 3*m < 2^n) :
    closed 1 n m + coeff (localPart M 0) m = 0 := by
  have y := coeff_congr (index_eq M (p:=0) (by positivity)) m
  rwa [coeff_add (index_analytic M _) (local_analytic M _),diagonal_zero M.pos e,
    ←inverse_zero M e v] at y

public lemma local_add (p : ℕ) :
    (fun c ↦ localPart M p c + small M (p+1) c) =ᶠ[𝓝 0] localPart M (p+1) := by
  filter_upwards [(small_analytic M 1).continuousAt.eventually_ne
    (by rw [small_zero M];norm_num : small M 1 0 ≠ 1)] with c h
  have e : small M (p+1) c = small M p c * small M 1 c := by
    rw [Forward.small,Forward.small,Forward.small,mul_add,pow_add]
  have l := sub_ne_zero.mpr h
  rw [localPart,localPart,e,Transfer.pole]
  field_simp
  ring

public lemma local_prefix (p m : ℕ) :
    coeff (localPart M 0) m +
      ∑ i ∈ Finset.range p, coeff (small M (i+1)) m = coeff (localPart M p) m := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,←add_assoc,ih,
      ←coeff_add (local_analytic M p) (small_analytic M (p+1))]
    exact coeff_congr (local_add M p) _

public theorem local_sum (e : 0 < m) (v : 3*m < 2^n) :
    closed 1 n m = ∑ i ∈ Finset.range m, coeff (small M (i+1)) m := by
  have y := local_prefix M (m+1) m
  have h : m < n*(m+1) :=
    lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_left _ M.pos)
  rw [local_vanish M h,Finset.sum_range_succ] at y
  have a : small M (m+1) = fun c ↦ c^(n*(m+1)) * (2 * Post.ratioAt M c)^(n*(m+1)) := by
    funext c
    rw [Forward.small,Post.mark,mul_left_comm (2:ℂ) c,mul_pow]
  rw [a,coeff_shift ((analyticAt_const.fun_mul (Post.ratio_analytic M)).fun_pow _),
    ite_eq_right (Nat.not_le.mpr h),add_zero] at y
  linear_combination local_zero M e v - y

public lemma small_change (N : Motion (n*p)) : small M p =ᶠ[𝓝 0] small N 1 := by
  have h := (M.analytic 1 (one_phase _ M.pos)).continuousAt.tendsto
  have l := (N.analytic 1 (one_phase _ N.pos)).continuousAt.tendsto
  rw [M.initial 1 (one_phase _ M.pos),inv_one] at h
  rw [N.initial 1 (one_phase _ N.pos),inv_one] at l
  filter_upwards [M.one,N.one,(h.add l).eventually_ne (show (1:ℂ)+1 ≠ 1 by norm_num)] with c a b e
  have s : M.move 1 c ^ 2 + c = M.move 1 c := (fixed_iff one_pos).mp a
  have t : N.move 1 c ^ 2 + c = N.move 1 c := (fixed_iff one_pos).mp b
  have d : N.move 1 c = M.move 1 c := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (N.move 1 c - M.move 1 c) * (M.move 1 c + N.move 1 c - 1) = 0 by
      linear_combination t - s)).resolve_right (sub_ne_zero.mpr e))
  rw [Forward.small,Forward.small,Post.mark,Post.mark,Post.ratioAt,Post.ratioAt,d,mul_one]

public lemma small_formula (t : 0 < p) (e : n*p ≤ m) :
    (m:ℂ) * coeff (small M p) m =
      (2:ℂ)^(n*p) * (↑(n*p):ℂ) * ((m-1+(m-n*p)).choose (m-n*p):ℂ) := by
  obtain ⟨N⟩ := has_motion (Nat.mul_pos M.pos t)
  rw [coeff_congr (small_change M N)]
  exact Transfer.local_coeff N e

end TracePair.Disk

end
end MandelbrotArea.Periods.RadialSum
