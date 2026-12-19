module

public import MandelbrotArea.RadialSumWeightedEndpoints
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
# Divided differences for the correction at each dyadic order
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Weighted
open MandelbrotArea.Periods.RadialSum.Affine
open scoped Classical

variable {χ : ℕ → ℝ} {t v u α β : ℝ} {f₀ : ↑components → ℝ}
open Candidate.Parity

@[expose] public def rate (t : ℝ) := (1+oddWeight)/(2*(8-t))

@[expose] public def input : ℕ → ℝ
  | 0 => π/2
  | k+1 => (masses k 0 + input k)/8

@[expose] public def feed (k : ℕ) (t : ℝ) := (1-oddWeight)*masses k t-pieces k t

public lemma feed_step (a : 0 ≤ t) (b : t ≤ 1) (k : ℕ) :
    feed k t = feed k 0 + t * feed (k+1) t := by
  unfold feed
  rw [areas_step a b k,pieces_step a b k]
  ring

public lemma feed_continuous (k : ℕ) : ContinuousOn (feed k) (Icc 0 1) :=
  (continuousOn_const.mul (masses_continuous k)).sub (pieces_continuous k)

public lemma rate_continuous : ContinuousOn rate (Icc 0 1) := by
  apply continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  intro t h
  have := h.2
  change 2 * (8-t) ≠ 0
  linarith

public lemma extend {F : ℝ → ℝ} (k : ℕ) (g : ContinuousOn F (Icc 0 1))
    (h : ∀ t ∈ Icc (0:ℝ) 1, feed k t = feed k 0 + t*F t) :
    EqOn (feed (k+1)) F (Icc 0 1) := by
  have e : EqOn (feed (k+1)) F (Ioc 0 1) := by
    intro t a
    have p := h t ⟨a.1.le,a.2⟩
    rw [feed_step a.1.le a.2 k] at p
    exact mul_left_cancel₀ a.1.ne' (add_left_cancel p)
  exact e.of_subset_closure (feed_continuous _) g Ioc_subset_Icc_self
    (by rw [closure_Ioc zero_ne_one])

public lemma split (a : 0 ≤ t) (b : t ≤ 1) :
    cost (tune 2 t) = oddWeight + t*rate t ∧
    slopeCost (tune 2 t) = oddBase + t*(rate t/2 + 1/(30*fourth)) := by
  rw [(factors a b).1,(factors a b).2,rate,oddWeight,oddBase,scale,top]
  have u := Affine.positive
  have v : 0 < 8-t := by linarith
  constructor <;> field_simp <;> ring

public theorem inflow (k : ℕ) :
    EqOn (feed (k+1)) (fun t ↦ rate t * (masses k t + input k) +
      (if k = 0 then π/(30*fourth) else 0)) (Icc 0 1) := by
  induction k with
  | zero =>
    apply extend 0
    · exact (rate_continuous.mul ((masses_continuous _).add continuousOn_const)).add
        continuousOn_const
    intro t u
    have a := split u.1 u.2
    rw [feed,feed,masses_zero t,pieces_zero u.1 u.2,odd_areas,
      pieces_zero le_rfl zero_le_one,start,oddSum,change,defect,a.1,a.2,input,ite_eq_left rfl]
    unfold outside
    ring
  | succ k ih =>
    apply extend (k+1)
    · exact (rate_continuous.mul ((masses_continuous _).add continuousOn_const)).add
        continuousOn_const
    intro t u
    rw [ih u,ih (left_mem_Icc.mpr zero_le_one),ite_eq_right (Nat.succ_ne_zero k)]
    simp only [areas_step u.1 u.2 k,input,rate,sub_zero]
    have v : 0 < 8-t := by linarith [u.2]
    field_simp
    ring

public theorem coefficient (k : ℕ) :
    pieces (k+1) 0 = (1-oddWeight)*masses (k+1) 0 -
      (1+oddWeight)/16*(masses k 0+input k) -
      (if k = 0 then π/(30*fourth) else 0) := by
  have h := inflow k (left_mem_Icc.mpr zero_le_one)
  simp only [feed,rate] at h
  linarith only [h]

end Weighted

end
end MandelbrotArea.Periods.RadialSum
