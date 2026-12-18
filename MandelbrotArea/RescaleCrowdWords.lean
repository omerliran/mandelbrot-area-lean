module

public import MandelbrotArea.RescaleCrowdUniform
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
# An orbit following any sequence of the separated disks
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

namespace Disks
variable {F : Fin m → ℂ} (h : Disks c n m r R F)
include h

public lemma word (w : ℕ → Fin m) (o : y ∈ closedBall c R) (k : ℕ) :
    ∃ x ∈ closedBall c R, ((quad c)^[n+1])^[k] x = y ∧
      ∀ i < k, ((quad c)^[n+1])^[i] x ∈ ball (F (w i)) r := by
  induction k generalizing w with
  | zero => exact ⟨y,o,rfl,fun i t ↦ False.elim (Nat.not_lt_zero i t)⟩
  | succ k ih =>
    obtain ⟨z,m,j,g⟩ := ih (fun i ↦ w (i+1))
    obtain ⟨x,t,u⟩ := h.onto (w 0) m
    refine ⟨x,h.inside _ (ball_subset_closedBall t),?_,?_⟩
    · rw [iterate_succ_apply,u,j]
    intro i l
    cases i with
    | zero => exact t
    | succ i =>
      rw [iterate_succ_apply,u]
      exact g i (Nat.lt_of_succ_lt_succ l)

public theorem orbit (w : ℕ → Fin m) :
    ∃ x ∈ closedBall c R, ∀ i : ℕ, (quad c)^[(n+1)*i] x ∈ closedBall (F (w i)) r := by
  let P (k : ℕ) : Set ℂ := closedBall c R ∩
    ⋂ i < k, ((quad c)^[(n+1)*i]) ⁻¹' closedBall (F (w i)) r
  have v (k) : IsCompact (P k) := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter (fun i _ ↦ isClosed_closedBall.preimage (iterate_entire c _).continuous))
  have g (k) : P (k+1) ⊆ P k := fun _ j ↦ ⟨j.1,mem_iInter₂.mpr
    (fun i l ↦ mem_iInter₂.mp j.2 i (Nat.lt_succ_of_lt l))⟩
  have e (k) : (P k).Nonempty := by
    obtain ⟨x,t,_,Y⟩ := h.word w (mem_closedBall_self h.outer.le) k
    refine ⟨x,t,mem_iInter₂.mpr fun i l ↦ ?_⟩
    rw [iterate_mul]
    exact ball_subset_closedBall (Y i l)
  obtain ⟨x,z⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    P g e (v 0) (fun k ↦ (v k).isClosed)
  exact ⟨x,(mem_iInter.mp z 0).1,fun i ↦ mem_iInter₂.mp
    (mem_iInter.mp z (i+1)).2 i (Nat.lt_succ_self i)⟩

public lemma separated {u v : Fin m} (a : u ≠ v)
    (b : x ∈ closedBall (F u) r) (d : y ∈ closedBall (F v) r) :
    2*r < dist x y := by
  linarith only [h.gap u v a,dist_triangle (F u) x (F v),dist_triangle x y (F v),
    mem_closedBall.mp b,dist_comm x (F u),mem_closedBall.mp d]

end Disks

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
