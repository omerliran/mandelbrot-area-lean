module

public import MandelbrotArea.RescalePassageMesh
public import MandelbrotArea.RimReturnGapHullDirections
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
# A circle through the parameter and the projection of enclosed centers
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

namespace Passage
open Ramified.Landing.FullPull.Gap Growth
open Complex (exp)
variable {C L : ℝ} {S : Set ℂ} {F G : ℂ → ℂ}

public lemma ring_hit (p : 0 < R) (t : 2*R ≤ L*D) (o : dist c a = R)
    (m : dist y a ≤ R) (e : ∃ i ≤ n, critical i y = 0)
    (h : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (L*D) → (∀ u ∈ S, clear u D n) →
      ∀ x ∈ solid S, ∀ i ≤ n, critical i x ≠ 0) :
    ∃ x ∈ sphere a R, ∃ z : ℂ, (∃ j < n, critical j z = 0) ∧ dist x z < D := by
  obtain ⟨i,l,g⟩ := e
  by_contra! J
  have C (u) (v : u ∈ sphere a R) : clear u D n := by
    intro z j k b w
    exact (mem_ball.mp j).not_ge (by rw [dist_comm]; exact J u v z ⟨k,b,w⟩)
  apply h (sphere a R) (isCompact_sphere _ _) (isPreconnected_sphere (by simp) a R)
    (mem_sphere.mpr o) ?_ C y ?_ i l g
  · intro z v
    rw [mem_closedBall]
    linarith only [dist_triangle_right z c a,mem_sphere.mp v,o,t]
  intro F d M _ v
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    d.diffContOnCl (fun _ b ↦ v _ (frontier_ball_subset_sphere b))
    (by rw [closure_ball a p.ne'];exact mem_closedBall.mpr m)

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
