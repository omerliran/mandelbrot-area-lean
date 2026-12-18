module

public import MandelbrotArea.RadialSumRotationCollision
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
# A nonvanishing chart factor at each period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace TracePair.Rotation

open Susceptibility
open Lauricella (K)

open Product

public lemma rotate (h : ‖a‖ = 1) (t : ‖z‖ ≤ 1) : ‖a*z‖ ≤ 1 := by
  rwa [norm_mul,h,one_mul]

public lemma nonzero (h : ‖a‖ = 1) : a ≠ 0 := norm_ne_zero_iff.mp (h ▸ one_ne_zero)

public lemma main_value (e : period U = 1) (t : ‖z‖ ≤ 1) :
    extended U z = z*(2-z)/4 := by
  have b := Collar.spec U
  have p : z ∈ closedBall (0:ℂ) (1+Collar.width U) :=
    mem_closedBall_zero_iff.mpr (t.trans (le_add_of_nonneg_right b.pos.le))
  obtain ⟨y,d⟩ := b.equation z p
  simp only [e,Nat.sub_self,cycleSystem,orbit,Prod.mk.injEq,quad,mul_one] at d
  rw [← d.2] at *
  linear_combination d.1

@[expose] public def base (U : ↑components) (a z : ℂ) :=
  if period U = 1 then a*(2-a*z)/4 else extended U (a*z)

public theorem base_value (U : ↑components) (h : ‖a‖ = 1) (t : ‖z‖ ≤ 1) :
    extended U (a*z) = (if period U = 1 then z else 1) * base U a z := by
  rw [base]
  split_ifs with e
  · rw [main_value e (rotate h t)]
    ring
  rw [one_mul]

public lemma base_ne (U : ↑components) (h : ‖a‖ = 1) (t : ‖z‖ ≤ 1) :
    base U a z ≠ 0 := by
  rw [base]
  split_ifs with e
  · refine div_ne_zero (mul_ne_zero (nonzero h) (sub_ne_zero.mpr fun d ↦ ?_)) (by norm_num)
    have b := rotate h t
    rw [← d] at b
    norm_num at b
  exact LogMean.Common.boundary_ne (by have := period_pos U; omega) (rotate h t)

public lemma base_analytic (U : ↑components) (h : ‖a‖ = 1) (t : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (base U a) z := by
  by_cases e : period U = 1
  · unfold base
    simp only [ite_eq_left e]
    exact (analyticAt_const.fun_mul
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id))).div_const
  unfold base
  simp only [ite_eq_right e]
  exact (at_circle U (rotate h t)).comp (analyticAt_const.fun_mul analyticAt_id)

public lemma base_conj (U : ↑components) (h : ‖a‖ = 1) (t : ‖z‖ ≤ 1) :
    base (mirror U) (conj a) (conj z) = conj (base U a z) := by
  rw [base,base,same_period]
  split
  · rw [map_div₀,map_mul,map_sub,map_ofNat,map_mul,map_ofNat]
  rw [← map_mul,reflection U (rotate h t)]

public lemma point_ne (U : ↑components) (t : ‖z‖ = 1) : extended U z ≠ 0 := by
  obtain ⟨r,u,e⟩ := positive_diagonal t U
  intro d
  rw [d,zero_mul] at e
  exact (show (r:ℂ) ≠ 0 by exact_mod_cast u.ne') e.symm

end TracePair.Rotation

end
end MandelbrotArea.Periods.RadialSum
