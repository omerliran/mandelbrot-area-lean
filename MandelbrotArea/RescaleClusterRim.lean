module

public import MandelbrotArea.RescaleClusterCut
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The outer boundary of a compact connected plane set is connected
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace ClusterPath
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S V W : Set ℂ}

public theorem shell (k : IsCompact S) (s : IsPreconnected S) :
    IsPreconnected (frontier (solid S)) := by
  let V := solid S
  have q : IsCompact V := Envelope.compact k
  have p : IsPreconnected V := by
    have Y := trim (V:=V) isPreconnected_univ q.isClosed s
      (fun _ h ↦ ⟨mem_univ _,Envelope.subset S h⟩) (fun _ h ↦ Envelope.rim k.isClosed h.2)
    simpa only [univ_inter] using Y
  have g : IsPreconnected Vᶜ := Envelope.exterior q (fun _ y F t C l w ↦
    y F t C l (fun _ x ↦ x F t C l w))
  obtain ⟨R,h⟩ := (q.insert 0).isBounded.subset_ball 0
  have r : 0 < R := by simpa using mem_ball.mp (h (.inl rfl))
  have u : V ⊆ ball (0:ℂ) R := fun _ y ↦ h (.inr y)
  let U := closure Vᶜ ∩ closedBall (0:ℂ) R
  have t : IsPreconnected U := by
    refine trim g.closure isClosed_closedBall (isPreconnected_sphere (by simp) 0 R)
      (fun x v ↦ ⟨subset_closure ?_,sphere_subset_closedBall v⟩) (fun _ b ↦ ?_)
    · exact fun y ↦ (mem_ball.mp (u y)).ne (mem_sphere.mp v)
    exact frontier_closedBall_subset_sphere b.2
  have i : V ∪ U = closedBall (0:ℂ) R := by
    refine (union_subset (u.trans ball_subset_closedBall) inter_subset_right).antisymm ?_
    intro z e
    exact or_iff_not_imp_left.mpr fun f ↦ ⟨subset_closure f,e⟩
  have l : solid (V ∪ U) ⊆ V ∪ U := by
    rw [i]
    exact fun z m ↦ mem_closedBall_zero_iff.mpr (m id differentiable_id R r.le
      fun _ w ↦ mem_closedBall_zero_iff.mp w)
  have d : V ∩ U = frontier V := by
    rw [frontier,q.isClosed.closure_eq]
    unfold U
    rw [closure_compl]
    exact Subset.antisymm (fun _ e ↦ ⟨e.1,e.2.1⟩) (fun _ e ↦ ⟨e.1,e.2,ball_subset_closedBall (u e.1)⟩)
  rw [show frontier (solid S) = V ∩ U from d.symm]
  exact Envelope.inter q p ((isCompact_closedBall _ _).inter_left isClosed_closure) t l

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
