module

public import MandelbrotArea.RadialSumCandidateTableBounds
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
# Turning the integer inequalities into a root in a fixed disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four.Table

open MandelbrotArea.Periods.RadialSum.Candidate.Grid
open Ops

variable {α : Type} [Ops α] {E : α → ℂ} {xs ys : List α} {p q : G}

public lemma residual (p : ‖z‖ ≤ 1) (q : ‖w‖ ≤ 1) (A : Bi) :
    ‖eval (eval number z) w A - number (linear A)*w‖ ≤ Ops.weight (remEq A) := by
  have v := (integer.disk p).disk q
  have k := v.bound (remEq A)
  rw [remEq,v.add_eq,eval,eval,eval,eval,eval,eval,neg_eq] at k
  convert k using 2
  · ring
  · rfl

namespace Tube

variable {a b : Tube}

@[expose] public def box (a : Tube) (d : ℕ) :=
  closedBall (number a.center/(d:ℂ)) ((a.bound:ℝ)/d)

public theorem root (u : a.check d = true) (g : 0 < d) (p : ‖z‖ ≤ 1) :
    ∃ x ∈ a.box d, eqn x z = 0 := by
  let A := form a.poly d a.width
  let F (t : ℂ) := 4096*(d:ℂ)^6*eqn ((eval number z a.poly+(a.width:ℂ)*t)/d) z
  have e : (d:ℂ) ≠ 0 := by exact_mod_cast g.ne'
  have v : DifferentiableOn ℂ F (closedBall 0 1) := by unfold F eqn; fun_prop
  have L : ∀ t : ℂ, ‖t‖ ≤ 1 → ‖F t-number (linear A)*t‖ ≤ Ops.weight (remEq A) := by
    intro t l
    have k := residual p l (form a.poly d a.width)
    rw [form_eval p l _ g] at k
    exact k
  obtain ⟨t,k,l⟩ := Candidate.Four.zero one_pos v L
    (by rw [mul_one]; exact a.first u)
  refine ⟨(eval number z a.poly+(a.width:ℂ)*t)/d,?_,?_⟩
  · rw [box,mem_closedBall,dist_eq_norm,← sub_div,norm_div,Complex.norm_natCast,
      div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < d),add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_natCast]
    linarith only [a.inside u p,mul_le_mul_of_nonneg_left k
      (by positivity : (0:ℝ) ≤ a.width)]
  · exact (mul_eq_zero.mp l).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ e))

public lemma exclusive (g : 0 < d)
    (l : (a.bound+b.bound)^2 < (a.center.add (neg b.center)).sq)
    (m : z ∈ a.box d) (n : z ∈ b.box d) : False := by
  have i := (dist_triangle_right _ _ z).trans (add_le_add
    (show dist (number a.center/d) z ≤ (a.bound:ℝ)/d by rw [dist_comm];exact mem_closedBall.mp m)
    (show dist (number b.center/d) z ≤ (b.bound:ℝ)/d by rw [dist_comm];exact mem_closedBall.mp n))
  rw [dist_eq_norm,← sub_div,norm_div,Complex.norm_natCast,← add_div,
    div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < d)] at i
  have u := pow_le_pow_left₀ (norm_nonneg _) i 2
  rw [sub_eq_add_neg,← neg_eq,← integer.add_eq,norm_number] at u
  exact l.not_ge (by change (a.center.add (neg b.center)).sq ≤ _; exact_mod_cast u)

end Tube

end Candidate.Four.Table

end
end MandelbrotArea.Periods.RadialSum
