module

public import MandelbrotArea.RadialSumTransferDiagonal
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
# Separation of the attracting fixed point in a weighted index trace
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Transfer

open Susceptibility Rotation Forward
open Real (circleAverage)
open LogMean Gap
variable {u v : ℂ}

variable (M : Motion n)

@[expose] public def pole (x : ℂ) := x/(x-1)
@[expose] public def index (p : ℕ) (c : ℂ) :=
  ∑ z ∈ phases n, eigen M z c ^ p * pole (eigen M z c)
@[expose] public def localPart (p : ℕ) (c : ℂ) :=
  small M p c * pole (small M 1 c)

public lemma pole_analytic (h : z ≠ 1) : AnalyticAt ℂ pole z :=
  analyticAt_id.div (analyticAt_id.fun_sub analyticAt_const) (sub_ne_zero.mpr h)

public lemma nonunit (e : z ∈ phases n) : eigen M z 0 ≠ 1 := by
  rw [eigen_zero M e]
  exact_mod_cast (one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) M.pos.ne').ne'

public lemma analytic_pole (e : z ∈ phases n) :
    AnalyticAt ℂ (fun c ↦ pole (eigen M z c)) 0 :=
  (pole_analytic (nonunit M e)).comp (eigen_analytic M e)

public lemma index_analytic (p : ℕ) : AnalyticAt ℂ (index M p) 0 :=
  Finset.analyticAt_fun_sum _ fun _ e ↦ ((eigen_analytic M e).fun_pow _).fun_mul (analytic_pole M e)

public lemma small_zero : small M 1 0 = 0 := by
  rw [small,Post.mark,zero_mul,mul_zero,mul_one,zero_pow M.pos.ne']

public lemma local_analytic (p : ℕ) : AnalyticAt ℂ (localPart M p) 0 :=
  (small_analytic M p).fun_mul
    ((pole_analytic (by rw [small_zero M];norm_num : small M 1 0 ≠ 1)).comp (small_analytic M 1))

public theorem split (F : ℂ → ℂ) : ∀ᶠ c in 𝓝[≠] (0:ℂ),
    (∑ z ∈ fixed c n, F (mulAt c z n)) =
      (∑ z ∈ phases n, F (eigen M z c)) + F (small M 1 c) := by
  filter_upwards [M.identifies,M.eventually_injective.filter_mono nhdsWithin_le_nhds,
    (Post.marks M).filter_mono nhdsWithin_le_nhds] with c y l e
  obtain ⟨a,b,d,g⟩ := e
  have w : ∑ z ∈ (phases n).erase 1, F (eigen M z c) =
      ∑ z ∈ fixed c n \ fixed c 1, F (mulAt c z n) := by
    rw [←y,Finset.sum_image (l.mono (Finset.erase_subset _ _))]
    rfl
  rw [Finset.sum_erase_eq_sub (one_phase n M.pos),
    Finset.sum_sdiff_eq_sub (fixed_inclusion one_pos (one_dvd _) M.pos)] at w
  have u : Post.mark M c ∈ fixed c 1 := (fixed_iff one_pos).mpr a
  have r : mulAt c (Post.mark M c) n = (2*Post.mark M c)^n :=
    inv_injective ((Post.fixed_weight u n).trans (inv_pow _ _))
  rw [Post.fixed_pair a d,Finset.sum_insert (by simpa using d),Finset.sum_singleton,b,r] at w
  rw [small,mul_one]
  unfold eigen at *
  linear_combination -w

public theorem index_eq (u : p < 2^n) :
    (fun c ↦ index M p c + localPart M p c)
      =ᶠ[𝓝 0] Forward.diagonal p n := by
  have y := (index_analytic M p).fun_add (local_analytic M p)
  apply (y.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (diagonal_analytic _ _).continuousAt).mp
  filter_upwards [split M (fun x ↦ x^p*pole x),eventually_allowed M.pos] with c i l
  have a : small M p c = small M 1 c ^ p := by rw [small,small,mul_one,pow_mul]
  rw [index,localPart,a,←i,Forward.trace_eq M.pos (l _ (dvd_refl _)) u]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [pole,pow_succ,mul_div_assoc]

public lemma local_vanish (h : m < n*p) : coeff (localPart M p) m = 0 := by
  have e : localPart M p = fun c ↦ c^(n*p) * ((2 * Post.ratioAt M c)^(n*p) * pole (small M 1 c)) := by
    funext c
    rw [localPart,small,Post.mark,mul_left_comm (2:ℂ) c,mul_pow,mul_assoc]
  have i : AnalyticAt ℂ (fun c ↦ (2 * Post.ratioAt M c)^(n*p) * pole (small M 1 c)) 0 :=
    ((analyticAt_const.fun_mul (Post.ratio_analytic M)).fun_pow _).fun_mul
      ((pole_analytic (by rw [small_zero M];norm_num : small M 1 0 ≠ 1)).comp (small_analytic M 1))
  rw [e,coeff_shift i,ite_eq_right (Nat.not_le.mpr h)]

public theorem index_coeff (e : 0 < m) (u : 2*m ≤ p) (v : p < 2^n) :
    coeff (index M p) m = ((2:ℂ)^(p+1))^n * closed (-(p:ℂ)) n m := by
  have a : m < n*p := (show m < p by omega).trans_le (Nat.le_mul_of_pos_left p M.pos)
  have y := coeff_congr (index_eq M v) m
  rwa [coeff_add (index_analytic M p) (local_analytic M p),local_vanish M a,add_zero,
    diagonal_coeff M.pos e u v] at y

end TracePair.Transfer

end
end MandelbrotArea.Periods.RadialSum
