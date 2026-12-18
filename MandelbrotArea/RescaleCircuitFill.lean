module

public import MandelbrotArea.RescaleCircuitShortMesh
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

/-!
# Taking deep return estimates through a filled set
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public lemma inside (k : IsCompact S) (d : 0 < K)
    (h : ∀ y ∈ S, Contacts.Deep y n K)
    (v : ∀ z ∈ solid S, ∀ i < n, critical i z ≠ 0)
    (o : x ∈ solid S) : Contacts.Deep x n K := by
  intro i l
  let f := fun z ↦ critical n z / critical i z
  have g : ∀ z ∈ solid S, DifferentiableAt ℂ f z := fun z w ↦
    (critical_entire n z).div (critical_entire i z) (v z w i l)
  have m : DiffContOnCl ℂ f (solid S) := by
    refine ⟨fun z t ↦ (g z t).differentiableWithinAt,?_⟩
    rw [(Envelope.closed S).closure_eq]
    exact fun z t ↦ (g z t).continuousAt.continuousWithinAt
  have e (z : ℂ) (w : z ∈ solid S) : ‖f z‖ ≤ 1/K ↔ K*‖critical n z‖ ≤ ‖critical i z‖ := by
    rw [show f z = critical n z / critical i z from rfl,norm_div,
      div_le_div_iff₀ (norm_pos_iff.mpr (v z w i l)) d,one_mul,mul_comm]
  apply (e x o).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Envelope.compact k).isBounded m _
    (subset_closure o)
  intro z t
  have r := Envelope.rim k.isClosed t
  exact (e z (Envelope.subset S r)).mpr (h _ r i l)

public lemma translated (o : x ∈ solid S) (q : z ∈ closedBall x D)
    (h : Differentiable ℂ f) (t : 0 ≤ T)
    (m : ∀ y ∈ S, ∀ w ∈ closedBall y D, ‖f w‖ ≤ T) : ‖f z‖ ≤ T := by
  have v : ‖f (x+(z-x))‖ ≤ T := by
    refine o (fun b ↦ f (b+(z-x))) (h.comp (differentiable_id.add (differentiable_const _))) _ t ?_
    intro y j
    apply m _ j
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,← dist_eq_norm]
  rwa [add_sub_cancel] at v

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
