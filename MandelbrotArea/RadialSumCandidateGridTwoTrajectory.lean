module

public import MandelbrotArea.RadialSumCandidateGridTwoErrors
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
# Simultaneous control of the orbit and four derivatives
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

public structure Close (h n : ℕ) (z : ℂ) (w : JetState) : Prop where
  value : ‖critical n z-w.s.a.val h‖ ≤ err h n
  param : ‖deriv (critical n) z-w.s.d.val h‖ ≤ err h n
  dyn : ‖Periods.dyn z n-w.s.j.val h‖ ≤ err h n
  order : ‖bend z n-w.e.val h‖ ≤ err h n
  cross : ‖mixed z n-w.b.val h‖ ≤ err h n

public lemma first_close (a : ‖z-C.val h‖ ≤ radius h) : Close h 0 z (baseState h C) := by
  have l := (small h).le
  constructor
  · simpa [critical,baseState,err] using a
  all_goals
    have zero : (G.mk 0 0).val h = 0 := by apply Complex.ext <;> simp [G.val]
    simp [baseState,critical,Periods.dyn,orbit,bend,mixed,unit_val,zero,err,l]

public theorem Close.next (b : Close h n z s₀) (f : s₀.limits h = true)
    (k : err h n ≤ 1) (v : ‖z-C.val h‖ ≤ radius h) :
    Close h (n+1) z (s₀.next h C) := by
  simp only [JetState.limits,Bool.and_eq_true] at f
  obtain ⟨⟨⟨⟨a,d⟩,j⟩,e⟩,m⟩ := f
  have r := err_min h n
  have p := (small h).le.trans r
  constructor
  · change ‖critical n z^2 + z - _‖ ≤ _
    rw [pow_two,JetState.next,State.step,G.sum,err_step]
    exact (near_sum (near_mul a a r k b.value b.value) v).trans (by linarith only [p,r])
  · rw [param_succ,mul_assoc,JetState.next,State.step,G.sum,unit_val,G.twice,
      add_sub_add_right_eq_sub,err_step]
    exact (near_double (near_mul a d r k b.value b.param)).trans (by linarith only [p])
  · rw [dyn_succ,mul_assoc,JetState.next,State.step,G.twice,err_step]
    exact (near_double (near_mul a j r k b.value b.dyn)).trans (by linarith only [p])
  · rw [bend,mul_assoc,pow_two,JetState.next,G.sum,G.twice,err_step]
    exact (near_sum (near_double (near_mul a e r k b.value b.order))
      (near_mul d d r k b.param b.param)).trans (by linarith only [p])
  · rw [mixed,mul_assoc,mul_assoc (2:ℂ) (deriv (critical n) z),JetState.next,G.sum,G.twice,
      G.twice,err_step]
    exact (near_sum (near_double (near_mul a m r k b.value b.cross))
      (near_double (near_mul d j r k b.param b.dyn))).trans (by linarith only [p])


public theorem through (g : Stable 40 n C s₀.s)
    (b : ∀ z : ℂ, ‖z-C.val 40‖ ≤ radius 40 → Close 40 n z s₀)
    (r : n+m ≤ 16) (l : steps 40 C t s₀ m = true) :
    ∃ v : JetState, Stable 40 (n+m) C v.s ∧ (∀ z : ℂ, ‖z-C.val 40‖ ≤ radius 40 → Close 40 (n+m) z v) ∧
      v.limits 40 = true ∧ v.valid 40 t = true := by
  induction m generalizing s₀ n with
  | zero =>
    rw [steps,Bool.and_eq_true] at l
    exact ⟨s₀,g,b,l⟩
  | succ m ih =>
    simp only [steps,Bool.and_eq_true,decide_eq_true_eq] at l
    have a := advance g (by omega) l.1.1.2 l.1.2
    have e : err 40 n ≤ 1 := (err_max (by omega)).trans (by norm_num)
    rw [show n+m.succ=n+1+m by omega]
    exact ih (s₀:=s₀.next 40 C) a (fun z h ↦ (b z h).next l.1.1.1 e h)
      (by omega) l.2

end Blocks

end Candidate.Grid

end
end MandelbrotArea.Periods.RadialSum
