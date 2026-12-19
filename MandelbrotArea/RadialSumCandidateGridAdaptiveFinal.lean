module

public import MandelbrotArea.RadialSumCandidateGridBlocks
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
# Area bounds certified by accumulated derivative errors
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

namespace Adaptive

variable {h t : ℕ} {f₀ : Frame} {C : G}

public theorem witness (s : Accurate h n C f₀) (r : f₀.ready h t = true) :
    ∃ M : ℝ, Orbit.Certified (C.val h) (radius h) n M ∧ (t:ℝ)/H*M^2 ≤ 1 := by
  simp only [Frame.ready,Bool.and_eq_true,decide_eq_true_eq] at r
  have v := r.2
  simp only [State.good,Bool.and_eq_true,decide_eq_true_eq] at v
  have a := unit_bound v.1.1.1 h
  have b := gap v.1.1.2
  have g : DifferentiableOn ℂ (fun u ↦ critical n (C.val h + u)) (closedBall 0 (radius h)) :=
    ((critical_entire _).comp (differentiable_const _ |>.add differentiable_id)).differentiableOn
  have q : ∀ u : ℂ, ‖u‖ ≤ radius h →
      ‖critical n (C.val h + u) - f₀.s.d.val h*u‖ ≤ (f₀.t:ℝ)*radius h^2 + radius h^2 := by
    intro u hu
    rw [show critical n (C.val h + u) - f₀.s.d.val h*u =
      critical n (C.val h + u) - f₀.s.a.val h - f₀.s.d.val h*u + f₀.s.a.val h by ring]
    exact (norm_add_le _ _).trans (add_le_add (s.error u hu) a)
  have p := small h
  have k : 200*((f₀.t:ℝ)+1)*radius h < 1 := by
    rw [radius,mul_one_div,div_lt_iff₀ (Grid.size h),one_mul]
    exact_mod_cast r.1.2
  have m : 2*((f₀.t:ℝ)*radius h^2 + radius h^2) < ‖f₀.s.d.val h‖*radius h := by
    linarith [mul_lt_mul_of_pos_right k p,mul_le_mul_of_nonneg_right b p.le]
  obtain ⟨z,f,e⟩ := Four.zero p g q m
  let x := C.val h + z
  refine ⟨‖centerDerivative x n‖,⟨x,by simpa [x,dist_eq_norm] using f,
    e,s.first z f,le_rfl⟩,?_⟩
  have w : ‖deriv (critical n) x‖^2 ≤ ‖f₀.s.d.val h‖^2 + 1/(H:ℝ) :=
    squared r.1.1 (derivative_le _ _).1 (norm_error (s.param z f))
  have j : ‖dyn x n‖^2 ≤ ‖f₀.s.j.val h‖^2 + 1/(H:ℝ) :=
    squared r.1.1 (derivative_le _ _).2 (s.dyn z f)
  refine le_trans ?_ (check_mass _ _ v.2)
  rw [centerDerivative,norm_mul,norm_mul,mul_pow,mul_pow,
    show ‖(2:ℂ)‖^2 = 4 by norm_num,mul_right_comm]
  gcongr

public lemma hit {z : ℂ} {M : ℝ} (a : Orbit.Certified z (radius h) n M)
    (b : (t:ℝ)/H*M^2 ≤ 1) : Blocks.Hits z h n t := by
  obtain ⟨U,f,g,k⟩ := a.component
  refine ⟨U,Collar.mem_block.mp f,?_,g⟩
  refine (mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ t/H)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left measureReal_nonneg b

public theorem sound (h : ℕ) :
    Blocks.Sound (fun n ↦ 19 ≤ n) h (Blocks.high h) := by
  intro u k
  simp only [Blocks.high,Bool.and_eq_true,decide_eq_true_eq] at k
  obtain ⟨v,w,q⟩ := trajectory (initial h u.c) k.2
  rw [zero_add] at w
  obtain ⟨M,g,l⟩ := witness w q
  exact ⟨Nat.succ_le_succ k.1,hit g l,hit g.conjugate l⟩

end Adaptive

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
