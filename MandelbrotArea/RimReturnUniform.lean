module

public import MandelbrotArea.RimReturnCorridor
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Uniform interior coordinates near every connected set in a bounded disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Shape

variable {U V W H P Q : Set ℂ}

public lemma finite_via {ι : Type*} {S : Set ι} (h : S.Finite)
    (A B : ι → Set ℂ) (p : 0 < R) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ i ∈ S, IsCompact (A i) → IsPreconnected (A i) →
      0 ∈ A i → IsOpen (B i) → A i ⊆ B i → B i ⊆ ball 0 R → A i ⊆ via (B i) r := by
  induction S,h using Set.Finite.induction_on with
  | empty => exact ⟨1/2,by constructor <;> norm_num,fun _ e ↦ (notMem_empty _ e).elim⟩
  | @insert i S _ _ ih =>
    obtain ⟨t,u,v⟩ := ih
    by_cases k : ∃ a ∈ Ioo (0:ℝ) 1, A i ⊆ via (B i) a
    · obtain ⟨a,l,m⟩ := k
      refine ⟨max t a,⟨u.1.trans_le (le_max_left _ _),max_lt u.2 l.2⟩,?_⟩
      intro j b d y q w z o
      rcases b with rfl|b
      · exact m.trans (via_mono (le_max_right _ _))
      exact (v j b d y q w z o).trans (via_mono (le_max_left _ _))
    refine ⟨t,u,?_⟩
    intro j b d y q w z o
    rcases b with rfl|b
    · exact (k (compact_via d y q w z p o)).elim
    exact v j b d y q w z o

@[expose] public def tube (U : Set ℂ) (ε : ℝ) := {z | ∃ x ∈ U, dist z x < ε}

/-- Only the relative thickness ε matters. No bound on how many
disks are needed in a given route is assumed here. -/
public theorem uniform (e : 0 < ε) :
    ∃ r ∈ Ioo (0:ℝ) 1, ∀ {U : Set ℂ}, IsPreconnected U → 0 ∈ U →
      U ⊆ closedBall 0 256 → U ⊆ via (tube U ε ∩ ball 0 1024) r := by
  let η := min (ε/4) 1
  have p : 0 < η := by unfold η;positivity
  have u : η ≤ 1 := min_le_right _ _
  have d : η ≤ ε/4 := min_le_left _ _
  obtain ⟨S,b,f,l⟩ := (isCompact_closedBall (0:ℂ) 256).finite_cover_balls p
  let A := fun T : Set ℂ ↦ ⋃ z ∈ T, closedBall z η
  let B := fun T : Set ℂ ↦ ⋃ z ∈ T, ball z (2*η)
  obtain ⟨r,h,w⟩ := finite_via f.powerset A B (show (0:ℝ) < 1024 by norm_num)
  refine ⟨r,h,?_⟩
  intro U j m q
  let T := {z ∈ S | (U ∩ closedBall z η).Nonempty}
  have F : T ⊆ S := fun _ t ↦ t.1
  have E : U ⊆ A T := by
    intro x v
    obtain ⟨z,k,y⟩ := mem_iUnion₂.mp (l (q v))
    have o := ball_subset_closedBall y
    exact mem_iUnion₂.mpr ⟨z,⟨k,_,v,o⟩,o⟩
  have C : IsPreconnected (A T) := by
    apply isPreconnected_of_forall 0
    intro x v
    obtain ⟨z,k,y⟩ := mem_iUnion₂.mp v
    refine ⟨U ∪ closedBall z η,union_subset E (fun x a ↦ mem_iUnion₂.mpr ⟨_,k,a⟩),
      Or.inl m,Or.inr y,j.union' k.2 (convex_closedBall _ _).isPreconnected⟩
  have J : A T ⊆ B T := by
    intro x v
    obtain ⟨z,k,y⟩ := mem_iUnion₂.mp v
    exact mem_iUnion₂.mpr ⟨z,k,closedBall_subset_ball (by linarith only [p]) y⟩
  have Y : B T ⊆ tube U ε ∩ ball 0 1024 := by
    intro x v
    obtain ⟨z,k,y⟩ := mem_iUnion₂.mp v
    obtain ⟨a,g,t⟩ := k.2
    refine ⟨⟨a,g,?_⟩,mem_ball_zero_iff.mpr ?_⟩
    · linarith only [mem_ball.mp y,mem_closedBall.mp t,dist_triangle_right x a z,d,e]
    have W := dist_triangle x z 0
    rw [dist_zero_right,dist_zero_right] at W
    linarith only [W,mem_ball.mp y,u,mem_closedBall_zero_iff.mp (b k.1)]
  have H := w T (mem_powerset F) ((f.subset F).isCompact_biUnion
    (fun z _ ↦ isCompact_closedBall z η)) C (E m)
    (isOpen_biUnion (fun _ _ ↦ isOpen_ball)) J (fun _ a ↦ (Y a).2)
  intro x v
  obtain ⟨G,g,t,n,o⟩ := H (E v)
  exact ⟨G,g,t,n.mono_right Y,o⟩

end Shape

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
