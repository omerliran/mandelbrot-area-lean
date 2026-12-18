module

public import MandelbrotArea.RescaleMotionExtension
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
# A small continuous motion of a frontier encloses every sufficiently interior point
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

namespace Motion
variable {S D : Set ℂ}

public theorem encloses (k : IsCompact S) (u : ContinuousOn f (frontier S))
    (p : 0 < ε) (h : ∀ x ∈ frontier S, ‖f x - x‖ ≤ ε)
    (b : closedBall y (2*ε) ⊆ S) : y ∈ solid (f '' frontier S) := by
  classical
  by_contra a
  let D := f '' frontier S
  have d : IsCompact D := (k.of_isClosed_subset isClosed_frontier k.isClosed.frontier_subset).image_of_continuousOn u
  have j : solid (solid D) ⊆ solid D :=
    fun _ q F t C l w ↦ q F t C l (fun _ x ↦ x F t C l w)
  obtain ⟨r,c,i,m,_⟩ := Envelope.avoid (Envelope.compact d) j (finite_singleton y)
    (disjoint_singleton_right.mpr a)
  obtain ⟨g,v,z,e,B,q⟩ := supported p k u h y
  let W := S.piecewise (r ∘ g) g
  have t : Continuous W := (c.comp v).piecewise (fun x hx ↦ i _
    (Envelope.subset D ⟨x,hx,(z hx).symm⟩)) v
  obtain ⟨x,l⟩ := onto (y:=y) (B:=B) t fun x hx ↦ by
    simp [W, (q x hx).1, (q x hx).2]
  by_cases w : x ∈ S
  · exact m (g x) (show r (g x) = y by simpa [W,w] using l)
  · have o : g x = y := by simpa [W,w] using l
    exact w (b (mem_closedBall.mpr (by rw [dist_comm,dist_eq_norm,← o]; exact e x)))

end Motion

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
