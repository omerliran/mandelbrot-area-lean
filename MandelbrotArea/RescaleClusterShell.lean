module

public import MandelbrotArea.RescaleClusterTangent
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
# Construct an enclosing connected set from a component of the thickened marks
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

public theorem enclose (p : 0 < D) (q : 0 ≤ r) (v : r+D ≤ d)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (g : ∀ x, Joins U (closedBall a r) (2*D) x → dist x a ≤ R)
    (e : c ∉ solid (island U (closedBall a r) D)) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ c ∈ S ∧
      S ⊆ closedBall c (R+D+d) ∧ (∀ x ∈ S, ∀ z ∈ U, D ≤ dist x z) ∧ a ∈ solid S := by
  let K := island U (closedBall a r) D
  have k : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (bounded g)
  have m : a ∈ closedBall a r := mem_closedBall_self q
  have n := joined U p Metric.isPreconnected_closedBall m
  have o : a ∈ K := seed p m
  have l : 0 ≤ R := dist_nonneg.trans (g a (.start m))
  have y : c ∈ closedBall c (d-r-D) := mem_closedBall_self (by linarith only [v])
  obtain ⟨x,i,j⟩ := attach Metric.isPreconnected_closedBall y e (tangent U p q v u)
  have t : IsCompact (frontier (solid K)) :=
    (Envelope.compact k).of_isClosed_subset isClosed_frontier (Envelope.closed K).frontier_subset
  refine ⟨closedBall c (d-r-D) ∪ frontier (solid K),(isCompact_closedBall _ _).union t,
    Metric.isPreconnected_closedBall.union x i j (shell k n),Or.inl y,?_,?_,
    Envelope.mono subset_union_right (fill k o)⟩
  · rintro z (w|w)
    · exact closedBall_subset_closedBall (by linarith only [l,p,q] : d-r-D ≤ R+D+d) w
    rw [mem_closedBall]
    have H := mem_closedBall.mp (bounded g (Envelope.rim k.isClosed w))
    linarith only [dist_triangle_right z c a,H,u]
  rintro y (w|w) z f
  · linarith only [dist_triangle z y c,dist_comm y z,mem_closedBall.mp w,h z f]
  exact avoid w f

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
