module

public import MandelbrotArea.CenterDiskSplit
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Ray.Analytic.Log
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.Connected.Clopen


import Ray.Multibrot.Bottcher
import Ray.Dynamics.Potential
import Ray.Multibrot.Basic

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Every tail accumulates at the full Julia boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical ENNReal

namespace MandelbrotArea.Periods.Parapuzzle
noncomputable section

open scoped NNReal
open Complex (I)
namespace Trail
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing Rim
open Renorm.Envelope
open RiemannSphere OneDimension
open Surgery.Flow
open Backward.Tube.Slice (ann)
open Complex (exp)
open scoped OnePoint RiemannSphere
open scoped ComplexConjugate

variable {c x y z w a b : ℂ} {r R B C ε δ K A : ℝ} {U V S T E X : Set ℂ}
  {f g : ℂ → ℂ} {F G : ℂ → ℂ → ℂ} {P : ℂ × ℂ → ℂ} {J L : ℂ → Set ℂ} {ι : Type} {n m i k : ℕ}

variable {H G₀ : ℂ ≃ₜ ℂ} {μ : Measure ℂ} {D : ℂ →L[ℝ] ℂ}
public lemma bounded_back (p : (quad a)^[n] z ∈ boundedSet a) : z ∈ boundedSet a := by
  induction n generalizing z with
  | zero => exact p
  | succ n ih =>
    rw [iterate_succ_apply] at p
    obtain ⟨B,b⟩ := ih p
    refine ⟨max ‖z‖ B,fun i ↦ ?_⟩
    cases i with
    | zero => exact le_max_left _ _
    | succ i => rw [iterate_succ_apply]; exact (b i).trans (le_max_right _ _)

/-- Every tail of the precritical tree accumulates at every boundary
point, with no hypothesis on the types of periodic orbits. -/
public theorem density (h : a ∈ M) (u : a ≠ 0) (v : x ∈ frontier (body a)) (n : ℕ) :
    x ∈ closure {z | ∃ i ≥ n, (quad a)^[i] z = 0} := by
  by_contra e
  obtain ⟨R,p,t⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds e)
  obtain ⟨y,l,b⟩ := Recurrence.escape_near v (half_pos p)
  apply b
  rw [← boundedSet_eq h]
  apply bounded_back (n:=n+1)
  have d (z) (j : z ∈ ball x R) (i : ℕ) (m : n ≤ i) : (quad a)^[i] z ≠ 0 :=
    fun g ↦ t j (subset_closure (show z ∈ {z | ∃ i ≥ n, (quad a)^[i] z = 0} from ⟨i,m,g⟩))
  let C := max 1 (2/‖a‖)
  refine ⟨Renorm.Visits.Punctures.cost 2 C * ‖a‖,fun i ↦ ?_⟩
  rw [← iterate_add_apply]
  let F := (quad a)^[i+(n+1)]
  have a₀ : AnalyticOnNhd ℂ F (ball x (2*(R/2))) :=
    fun z _ ↦ (Envelope.entire _ _).analyticAt z
  have q (z) (j : z ∈ ball x (2*(R/2))) : F z ≠ 0 ∧ F z ≠ a := by
    rw [show 2*(R/2) = R by ring] at j
    refine ⟨d z j _ (by omega),fun g ↦ ?_⟩
    have k : (quad a)^[i+n] z ^ 2 + a = 0 + a := by
      rw [zero_add]
      have r : (quad a)^[i+n+1] z = a := by rw [add_assoc];exact g
      rwa [iterate_succ_apply',quad] at r
    exact d z j _ (by omega) (eq_zero_of_pow_eq_zero (add_right_cancel k))
  have X : x ∈ body a := (body_compact h).isClosed.frontier_subset v
  have m : ‖F x - 0‖ ≤ C * ‖a-0‖ := by
    rw [sub_zero,sub_zero]
    exact (show ‖F x‖ ≤ 2 from X _).trans
      ((div_le_iff₀ (norm_pos_iff.mpr u)).mp (le_max_right _ _))
  have b₀ := Surgery.FlightPressure.Chart.Plane.two (half_pos p) u.symm a₀ q
    (mem_closedBall_self (half_pos p).le) (ball_subset_closedBall l)
    (le_max_left 1 (2/‖a‖)) m
  simpa only [sub_zero] using b₀

end Trail
end
end MandelbrotArea.Periods.Parapuzzle
