module

public import MandelbrotArea.RadialSumCandidateFourJet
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
# An analytic enclosure from each rational quadratic approximation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Four

namespace Probe

variable {p : Probe} {t : ℂ}

private lemma plus (a : ‖z‖ ≤ x) (b : ‖w‖ ≤ y) :
    ‖z+w‖ ≤ x+y := (norm_add_le _ _).trans (add_le_add a b)

private lemma times (a : ‖z‖ ≤ x) (b : ‖w‖ ≤ y) :
    ‖z*w‖ ≤ x*y := by
  rw [norm_mul]
  exact mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)

private lemma power (a : ‖z‖ ≤ x) (n : ℕ) :
    ‖z^n‖ ≤ x^n := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) a _

private lemma small_left (h : ‖z‖ ≤ 1) (a : ‖w‖ ≤ y) :
    ‖z*w‖ ≤ y := by simpa using times h a

private lemma small_right (a : ‖z‖ ≤ x) (h : ‖w‖ ≤ 1) :
    ‖z*w‖ ≤ x := by simpa using times a h

public theorem control (p : Probe) (hz : ‖z‖ ≤ 1) (ht : ‖t‖ ≤ p.r) :
    ‖eqn (p.point z+t) z - p.a1*t‖ ≤ p.error := by
  let T := ‖p.u‖+‖p.v‖+p.r
  let s := p.u*z+p.v*z^2+t
  have h₂ : ‖z^2‖ ≤ 1 := by simpa using power hz 2
  have h₄ : ‖z^4‖ ≤ 1 := by simpa using power hz 4
  have u : ‖p.u*z‖ ≤ ‖p.u‖ := small_right le_rfl hz
  have v : ‖p.v*z^2‖ ≤ ‖p.v‖ := small_right le_rfl h₂
  have l : ‖s‖ ≤ T := plus (plus u v) ht
  have j : ‖p.f0+(p.f1+(p.f2+p.f3*z)*z)*z‖ ≤
      ‖p.f0‖+‖p.f1‖+‖p.f2‖+‖p.f3‖ := by
    simp only [add_assoc]
    exact plus le_rfl (small_right (plus le_rfl
      (small_right (plus le_rfl (small_right le_rfl hz)) hz)) hz)
  rw [residual]
  unfold error loss
  dsimp only
  refine plus (plus (plus (plus (plus j ?_) ?_) ?_) ?_) ?_
  · exact times le_rfl (plus (small_right (power le_rfl 2) h₄) (times ht (plus (plus u v) l)))
  · exact times le_rfl (times (plus v ht)
      (plus (plus (power l 2) (times l u)) (power u 2)))
  · exact times (power l 4) (plus (plus le_rfl (times le_rfl l)) (power l 2))
  · refine small_left hz (plus (plus (times le_rfl ht)
      (times le_rfl (times (plus v ht) (plus l u))))
      (times (power l 3) (plus le_rfl ?_)))
    change ‖s/16‖ ≤ T/16
    rw [norm_div]
    norm_num
    exact div_le_div_of_nonneg_right l (by norm_num)
  · refine small_left h₂ ((norm_sub_le _ _).trans
      (add_le_add (times le_rfl (plus v ht)) ?_))
    change ‖s^2/256‖ ≤ T^2/256
    rw [norm_div]
    norm_num
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) l 2) (by norm_num)

public structure Valid (p : Probe) : Prop where
  radius : 0 < p.r
  regular : p.u ≠ 0
  error_lt : 2*p.error < ‖p.a1‖ * p.r
  width : 0 ≤ p.R-p.r
  cover : ‖p.u‖^2+4*‖p.v‖^2 ≤ (p.R-p.r)^2

public theorem contains (h : p.Valid) (a : ‖z‖ ≤ 1) :
    ∃ c ∈ closedBall p.center p.R, eqn c z = 0 := by
  let F := fun t ↦ eqn (p.point z + t) z
  have d : DifferentiableOn ℂ F (closedBall 0 p.r) := by unfold F eqn; fun_prop
  obtain ⟨t,v,e⟩ := Candidate.Four.zero h.radius d (fun _ ↦ p.control a) h.error_lt
  refine ⟨p.point z+t,?_,e⟩
  rw [mem_closedBall,dist_eq_norm,center,point,
    show p.c+p.u*z+p.v*z^2+t-(p.c+shift p.u p.v) =
      p.u*z + (p.v*z^2-shift p.u p.v) + t by ring]
  exact (plus (disk h.regular a h.width h.cover) v).trans (by linarith)

end Probe

end Candidate.Four

end
end MandelbrotArea.Periods.RadialSum
