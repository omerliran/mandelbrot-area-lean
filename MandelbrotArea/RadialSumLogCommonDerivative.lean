module

public import MandelbrotArea.RadialSumLogCommonContacts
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
# Endpoint differentiation of the compressed multiplier series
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

namespace Common

open Gap

public lemma unique_at_one :
    UniqueDiffWithinAt ℂ (ball (0:ℂ) 1) 1 := by
  have v : (1:ℂ) ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,norm_one]
  rw [uniqueDiffWithinAt_iff_accPt,accPt_iff_frequently]
  refine (mem_closure_iff_frequently.mp v).mono fun w h ↦ ⟨?_,h⟩
  intro e
  simp [e] at h

variable {a : ℕ → ℂ}

public lemma deriv_bound (h : 0 < q) (l : 0 ≤ B)
    (t : ∀ m : ℕ, ‖a m‖ ≤ (m:ℝ)^2 * B * (3/4:ℝ)^(q*m))
    (m : ℕ) (z : ℂ) (u : z ∈ ball (0:ℂ) (6/5)) :
    ‖a m * ((↑(q*m):ℂ) * z^(q*m-1))‖ ≤
      (m:ℝ)^3 * (9/10:ℝ)^m * (q*B) := by
  have y : ‖z‖^(q*m-1) ≤ (6/5:ℝ)^(q*m) :=
    (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp u).le _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
  rw [norm_mul,norm_mul,Complex.norm_natCast,norm_pow,Nat.cast_mul]
  refine (mul_le_mul (t m) (mul_le_mul_of_nonneg_left y (by positivity))
    (by positivity) (by positivity)).trans ?_
  have v : (9/10:ℝ)^(q*m) ≤ (9/10)^m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left m h)
  conv at v => lhs; rw [show (9/10:ℝ)=(3/4)*(6/5) by norm_num,mul_pow]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
      (show 0 ≤ (m:ℝ)^3 by positivity)) (show 0 ≤ (q:ℝ)*B by positivity))

public theorem weighted (h : 0 < q) (l : 0 ≤ B)
    (t : ∀ m : ℕ, ‖a m‖ ≤ (m:ℝ)^2 * B * (3/4:ℝ)^(q*m))
    (s : ∀ z : ℂ, ‖z‖ ≤ 1 → HasSum (fun m ↦ a m * z^(q*m)) (f z))
    (d : DifferentiableAt ℂ f 1) :
    HasSum (fun m ↦ a m * ((↑(q*m):ℂ))) (deriv f 1) := by
  let g := fun m (z : ℂ) ↦ a m * z^(q*m)
  let v := fun m (z : ℂ) ↦ a m * ((↑(q*m):ℂ) * z^(q*m-1))
  have r := (summable_pow_mul_geometric_of_norm_lt_one 3
    (r:=(9/10:ℝ)) (by norm_num)).mul_right ((q:ℝ)*B)
  have u : (1:ℂ) ∈ ball (0:ℂ) (6/5) := by rw [mem_ball_zero_iff,norm_one]; norm_num
  have b := hasDerivAt_tsum_of_isPreconnected (g:=g) (g':=v) r isOpen_ball
    (convex_ball (0:ℂ) _).isPreconnected
    (fun m z _ ↦ (hasDerivAt_pow _ z).const_mul _) (deriv_bound h l t)
    u (s 1 (by simp)).summable u
  have e : (∑' m, v m 1) = deriv f 1 := by
    apply unique_at_one.eq_deriv _ _ d.hasDerivAt.hasDerivWithinAt
    exact b.hasDerivWithinAt.congr (fun z y ↦ (s _ (mem_ball_zero_iff.mp y).le).tsum_eq.symm)
      (s 1 (by simp)).tsum_eq.symm
  have k : Summable (fun m ↦ v m 1) :=
    r.of_norm_bounded fun m ↦ deriv_bound h l t m 1 u
  rw [← e]
  simpa only [v,one_pow,mul_one] using k.hasSum

end Common

end LogMean

end
end MandelbrotArea.Periods.RadialSum
