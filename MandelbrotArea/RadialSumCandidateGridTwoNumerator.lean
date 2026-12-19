module

public import MandelbrotArea.RadialSumCandidateGridTwoTrajectory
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
# A lower bound for the squared numerator in the second coefficient
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Blocks

open Orbit.Quadratic

variable {h t : ℕ} {C D : G} {s₀ : JetState} {z₀ : ℂ}

public lemma Close.num (b : Close 40 n z s₀) (f : s₀.limits 40 = true)
    (k : n ≤ 16) (g : fits 40 (s₀.prod 40) = true) :
    ‖numerator z n - (s₀.num 40).val 40‖ ≤ 1/10^20 := by
  simp only [JetState.limits,Bool.and_eq_true] at f
  obtain ⟨⟨⟨⟨_,d⟩,j⟩,e⟩,m⟩ := f
  have r := err_min 40 n
  have p := (small 40).le.trans r
  have P : err 40 n ≤ 1 := (err_max k).trans (by norm_num)
  have u := near_sum (near_mul m d r P b.cross b.param) (near_mul j e r P b.dyn b.order)
  have L := near_mul d j r P b.param b.dyn
  have Q := near_mul g g (by linarith only [p,r] : radius 40 ≤ 200002*err 40 n)
    (by linarith only [err_max k]) L L
  rw [numerator,mul_comm ((Periods.dyn z n)^2),← mul_pow,pow_two,JetState.num,G.sum,G.sum]
  exact (near_sum u Q).trans (by linarith only [err_max k])

private lemma squares (a : 0 ≤ x) (b : x ≤ 10^8)
    (e : x ≤ y+1/10^20) (s : 0 ≤ y) : x^2 ≤ y^2+1/1000 := by
  rcases le_total x y with h|h
  · exact (pow_le_pow_left₀ a h 2).trans (by linarith)
  have v := mul_le_mul (show x-y ≤ 1/10^20 by linarith)
    (show x+y ≤ 2*10^8 by linarith) (by linarith) (by norm_num)
  linarith

public theorem Close.lower (b : Close 40 n z s₀) (f : s₀.limits 40 = true)
    (k : n ≤ 16) (g : fits 40 (s₀.prod 40) = true)
    (p : (s₀.num 40).sq ≤ 10^16 * L 40^2) :
    ((s₀.num 40).sq:ℝ)/(L 40:ℝ)^2 ≤ ‖numerator z n‖^2 + 1/1000 := by
  rw [← G.norm_sq]
  have v : ‖(s₀.num 40).val 40‖ ≤ 10^8 := by
    have u : (s₀.num 40).sq ≤ (10^8)^2 * L 40^2 := by
      rwa [← pow_mul]
    exact_mod_cast size_checked u
  have t := b.num f k g
  rw [norm_sub_rev] at t
  exact squares (norm_nonneg _) v (norm_error t) (norm_nonneg _)

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
