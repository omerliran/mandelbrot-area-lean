module

public import MandelbrotArea.RadialSumCandidateGridState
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
# From successful integer tests to exact critical centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Candidate.Grid

variable {h t : ℕ} {s₀ : State} {C : G}

public lemma unit_bound (v : C.sq ≤ pad^2) (h : ℕ) :
    ‖C.val h‖ ≤ radius h ^ 2 := by
  have k : radius h ^ 2 = (pad:ℝ)/L h := by
    rw [radius,L]
    push_cast
    have p := size h
    have u : 0 < (pad:ℝ) := by unfold pad; positivity
    field_simp
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [G.norm_sq,k,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast v

public lemma gap (v : L h ^ 2 ≤ 10000*C.sq) : 1/100 ≤ ‖C.val h‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [G.norm_sq,le_div_iff₀ (pow_pos (pos h) _)]
  have a : (L h:ℝ)^2 ≤ 10000*(C.sq:ℝ) := by exact_mod_cast v
  linarith

public lemma check_mass (d j : G)
    (v : 4*t*(H*d.sq+L h ^ 2)*(H*j.sq+L h ^ 2) ≤ H^3*L h ^ 4) :
    (t:ℝ)/H * (4*(‖d.val h‖^2 + 1/H)*(‖j.val h‖^2 + 1/H)) ≤ 1 := by
  have u := pos h
  have s : 0 < (H:ℝ) := by unfold H; positivity
  have a : 4*(t:ℝ)*((H:ℝ)*d.sq+(L h:ℝ)^2)*((H:ℝ)*j.sq+(L h:ℝ)^2) ≤
      (H:ℝ)^3*(L h:ℝ)^4 := by exact_mod_cast v
  rw [G.norm_sq,G.norm_sq]
  field_simp
  linarith

public theorem witness (d : n ≤ h) (s : Stable h n C s₀) (v : s₀.good h t = true) :
    ∃ M : ℝ, Orbit.Certified (C.val h) (radius h) n M ∧ (t:ℝ)/H*M^2 ≤ 1 := by
  simp only [State.good,Bool.and_eq_true,decide_eq_true_eq] at v
  have a := unit_bound v.1.1.1 h
  have b := gap v.1.1.2
  have k := fine d
  have g : DifferentiableOn ℂ (fun u ↦ critical n (C.val h + u)) (closedBall 0 (radius h)) :=
    ((critical_entire _).comp (differentiable_const _ |>.add differentiable_id)).differentiableOn
  have q : ∀ u : ℂ, ‖u‖ ≤ radius h →
      ‖critical n (C.val h + u) - s₀.d.val h*u‖ ≤ 64^n*radius h^2 + radius h^2 := by
    intro u hu
    rw [show critical n (C.val h + u) - s₀.d.val h*u =
      critical n (C.val h + u) - s₀.a.val h - s₀.d.val h*u + s₀.a.val h by ring]
    exact (norm_add_le _ _).trans (add_le_add (s.enclosed.error u hu) a)
  have p := small h
  have u : radius h ≤ 1/10^14 := by
    simpa using fine (Nat.zero_le h)
  have m : 2*(64^n*radius h^2 + radius h^2) < ‖s₀.d.val h‖*radius h := by
    linarith [mul_le_mul_of_nonneg_right k p.le,mul_le_mul_of_nonneg_right b p.le,
      mul_le_mul_of_nonneg_right u p.le]
  obtain ⟨z,f,e⟩ := Four.zero p g q m
  let x := C.val h + z
  refine ⟨‖centerDerivative x n‖,⟨x,by simpa [x,dist_eq_norm] using f,
    e,s.enclosed.first z f,le_rfl⟩,?_⟩
  have w : ‖deriv (critical n) x‖^2 ≤ ‖s₀.d.val h‖^2 + 1/(H:ℝ) :=
    derivative_sq d s.d (norm_error (s.enclosed.param z f))
  have j : ‖dyn x n‖^2 ≤ ‖s₀.j.val h‖^2 + 1/(H:ℝ) :=
    derivative_sq d s.j (s.enclosed.dyn z f)
  refine le_trans ?_ (check_mass _ _ v.2)
  rw [centerDerivative,norm_mul,norm_mul,mul_pow,mul_pow,
    show ‖(2:ℂ)‖^2 = 4 by norm_num,mul_right_comm]
  gcongr

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
