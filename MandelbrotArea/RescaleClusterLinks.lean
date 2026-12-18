module

public import MandelbrotArea.RescaleClusterRim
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
import Mathlib.Analysis.Complex.AbsMax

/-!
# Thickening all chains from a connected starting set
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

open Factor

/-- Begin on a seed set, then take steps through the marked points. -/
public inductive Joins (U S : Set ℂ) (δ : ℝ) : ℂ → Prop where
  | start {x : ℂ} (m : x ∈ S) : Joins U S δ x
  | next {x y : ℂ} (h : Joins U S δ x) (m : y ∈ U) (d : dist x y ≤ δ) : Joins U S δ y

@[expose] public def island (U S : Set ℂ) (D : ℝ) :=
  closure (band {x | Joins U S (2*D) x} D)

public lemma seed (p : 0 < D) (m : x ∈ S) : x ∈ island U S D :=
  subset_closure (contains p (Joins.start m : Joins U S (2*D) x))

public lemma piece (p : 0 < D) (s : IsPreconnected S) (m : a ∈ S)
    (h : Joins U S (2*D) x) :
    ∃ V ⊆ band {x | Joins U S (2*D) x} D, a ∈ V ∧ closedBall x D ⊆ V ∧ IsPreconnected V := by
  induction h with
  | @start x k =>
    refine ⟨S ∪ closedBall x D,union_subset (fun _ e ↦ contains p (Joins.start e : Joins U S (2*D) _))
      (fun y w ↦ ⟨x,Joins.start k,mem_closedBall.mp w⟩),Or.inl m,
      subset_union_right,s.union x k (mem_closedBall_self p.le) Metric.isPreconnected_closedBall⟩
  | @next x y h o d ih =>
    obtain ⟨V,v,i,b,g⟩ := ih
    refine ⟨V ∪ closedBall y D,union_subset v
      (fun z w ↦ ⟨y,h.next o d,mem_closedBall.mp w⟩),Or.inl i,
      subset_union_right,g.union (midpoint ℝ x y) (b ?_) ?_ Metric.isPreconnected_closedBall⟩
    · rw [mem_closedBall,dist_midpoint_left]
      norm_num
      linarith
    rw [mem_closedBall,dist_midpoint_right]
    norm_num
    linarith

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
