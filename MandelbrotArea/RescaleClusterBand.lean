module

public import MandelbrotArea.RescaleClusterLinks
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
# Distance of the outer boundary from all marked points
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

public lemma joined (U : Set ℂ) (p : 0 < D) (s : IsPreconnected S) (m : a ∈ S) :
    IsPreconnected (island U S D) := by
  apply IsPreconnected.closure
  apply isPreconnected_of_forall_pair
  rintro x ⟨v,u,t⟩ y ⟨w,e,j⟩
  obtain ⟨A,b,k,l,g⟩ := piece p s m u
  obtain ⟨B,o,r,z,f⟩ := piece p s m e
  exact ⟨A ∪ B,union_subset b o,Or.inl (l (mem_closedBall.mpr t)),
    Or.inr (z (mem_closedBall.mpr j)),g.union a k r f⟩

public lemma avoid (v : x ∈ frontier (solid (island U S D))) (o : z ∈ U) :
    D ≤ dist x z := by
  by_contra! b
  have g := Envelope.rim (S:=island U S D) isClosed_closure v
  obtain ⟨y,⟨t,u,q⟩,h⟩ := Metric.mem_closure_iff.mp g _ (sub_pos.mpr b)
  have J := Joins.next u o (by
    linarith only [q,h,dist_triangle t y z,dist_triangle y x z,dist_comm y t,dist_comm y x])
  apply v.2
  exact interior_maximal (show ball z D ⊆ solid (island U S D) from fun w e ↦
    Envelope.subset _ (subset_closure ⟨z,J,(mem_ball.mp e).le⟩)) isOpen_ball (mem_ball.mpr b)

public lemma bounded (g : ∀ x, Joins U S (2*D) x → dist x a ≤ R) :
    island U S D ⊆ closedBall a (R+D) := by
  apply closure_minimal _ isClosed_closedBall
  rintro z ⟨y,b,h⟩
  rw [mem_closedBall]
  linarith only [dist_triangle z y a,h,g _ b]

public lemma attach (s : IsPreconnected S) (m : c ∈ S) (h : c ∉ V)
    (i : (S ∩ V).Nonempty) : (S ∩ frontier V).Nonempty := by
  obtain ⟨y,n,k⟩ := i
  obtain ⟨x,v,t,j⟩ := isPreconnected_closed_iff.mp s (closure V) (closure Vᶜ)
    isClosed_closure isClosed_closure (fun z _ ↦
      (em (z ∈ V)).elim (fun t ↦ Or.inl (subset_closure t)) fun t ↦ Or.inr (subset_closure t))
    ⟨y,n,subset_closure k⟩ ⟨c,m,subset_closure h⟩
  exact ⟨x,v,t,by rwa [closure_compl] at j⟩

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
