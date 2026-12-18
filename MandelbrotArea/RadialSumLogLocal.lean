module

public import MandelbrotArea.RadialSumPairHypergeometric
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
# The nonfixed multipliers near the center of the main cardioid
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

public theorem away (h : ‖c‖ < 1/8) (t : 1 < p)
    (v : z ∈ exactPoints c p) : 1/3 < ‖z‖ := by
  have b := (exact_iff (by omega)).mp v
  have s : IsPeriodicPt (quad c) p z := (fixed_iff (by omega)).mp (exact_fixed v)
  have d : 0 < ‖quad c z - z‖ := by
    rw [norm_pos_iff,sub_ne_zero]
    intro e
    have l := minimalPeriod_eq_one_iff_isFixedPt.mpr (show IsFixedPt (quad c) z from e)
    omega
  by_contra! a
  have w (i : ℕ) : ‖point c z i‖ ≤ 1/3 := by
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [point_step,quad]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      nlinarith [norm_nonneg (point c z i)]
  have y (i : ℕ) (b : ‖quad c (point c z i) - point c z i‖ ≤ ‖quad c z - z‖) :
      ‖quad c (point c z (i+1)) - point c z (i+1)‖ < ‖quad c z - z‖ := by
    have e : quad c (point c z (i+1)) - point c z (i+1) =
        (point c z (i+1)+point c z i)*(quad c (point c z i)-point c z i) := by
      rw [point_step]
      unfold quad
      ring
    rw [e,norm_mul]
    refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_lt ?_
    exact mul_lt_of_lt_one_left d ((norm_add_le _ _).trans_lt (by linarith [w (i+1),w i]))
  have l (i : ℕ) : ‖quad c (point c z i) - point c z i‖ ≤ ‖quad c z - z‖ := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (y i ih).le
  have u := y (p-1) (l _)
  rw [Nat.sub_add_cancel (by omega : 0 < p),show point c z p = z from s.eq] at u
  exact (lt_irrefl _) u

public abbrev Circle (p : ℕ) := {x : ℂ × ℂ // x.2 ∈ exactPoints x.1 p}
public abbrev coord (x : Circle p) := x.val.1
public abbrev origin (x : Circle p) := x.val.2
public abbrev track (x : Circle p) (i : ℕ) := point (coord x) (origin x) i
@[expose] public def near (p : ℕ) : Filter (Circle p) := comap coord (𝓝 0)

public lemma tends (p : ℕ) : Tendsto (coord (p:=p)) (near p) (𝓝 0) := tendsto_comap

public theorem stable (t : 1 < p) :
    ∀ᶠ x : Circle p in near p, ∀ i, 1/3 < ‖track x i‖ := by
  filter_upwards [(tends p).eventually (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1/8))]
    with x h
  intro i
  have a : 0 < p := by omega
  have u : IsPeriodicPt (quad (coord x)) p (origin x) :=
    (fixed_iff a).mp (exact_fixed x.property)
  refine away (mem_ball_zero_iff.mp h) t ((exact_iff a).mpr ?_)
  exact (minimalPeriod_apply_iterate ⟨p,a,u⟩ _).trans ((exact_iff a).mp x.property)

public theorem correction (t : 1 < p) (i : ℕ) :
    Tendsto (fun x : Circle p ↦ coord x / track x i) (near p) (𝓝 0) := by
  have h := (tends p).norm.mul_const 3
  rw [norm_zero,zero_mul] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [stable t] with x l
  have b := l i
  rw [norm_div,div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (coord x)]

public lemma track_ne (t : 1 < p) (i : ℕ) :
    ∀ᶠ x : Circle p in near p, track x i ≠ 0 := by
  filter_upwards [stable t] with x h
  exact norm_pos_iff.mp (by linarith [h i])

public theorem ratio (t : 1 < p) (i : ℕ) :
    Tendsto (fun x : Circle p ↦ mulAt (coord x) (origin x) i * origin x / track x i)
      (near p) (𝓝 ((2:ℂ)^i)) := by
  induction i with
  | zero =>
    rw [pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [track_ne t 0] with x h
    change 1 = 1 * track x 0 / track x 0
    rw [one_mul,div_self h]
  | succ i ih =>
    have h := (((correction t (i+1)).const_sub 1).const_mul 2).mul ih
    rw [sub_zero,mul_one,← pow_succ'] at h
    refine h.congr' ?_
    filter_upwards [track_ne t i,track_ne t (i+1)] with x a b
    have l : track x (i+1) = track x i ^ 2 + coord x := point_step _ _ _
    rw [mulAt_step,show point (coord x) (origin x) i = track x i by rfl]
    field_simp
    rw [l]
    ring

public theorem multiplier (t : 1 < p) :
    Tendsto (fun x : Circle p ↦ mulAt (coord x) (origin x) p)
      (near p) (𝓝 ((2:ℂ)^p)) := by
  refine (ratio t p).congr' ?_
  filter_upwards [track_ne t p] with x b
  have e : track x p = origin x :=
    (fixed_iff (by omega : 0 < p)).mp (exact_fixed x.property)
  rw [← e,mul_div_cancel_right₀ _ b]

end LogMean

end
end MandelbrotArea.Periods.RadialSum
