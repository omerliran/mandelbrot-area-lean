module

public import MandelbrotArea.RescaleClusterShell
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
# A chain of marks crosses the annulus whenever an enclosing set is impossible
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

public lemma reaches (p : 0 < D) (q : 0 ≤ r) (v : r+2*D ≤ d)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (t : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (2*d) → (∀ x ∈ S, ∀ z ∈ U, D ≤ dist x z) → a ∉ solid S) :
    ∃ z ∈ U, Joins U (closedBall a r) (2*D) z ∧ d-2*D < dist z a := by
  by_contra! X
  have g (x) (w : Joins U (closedBall a r) (2*D) x) : dist x a ≤ d-2*D := by
    cases w with
    | start b => linarith only [mem_closedBall.mp b,v]
    | next j m y => exact X _ m (j.next m y)
  have e : c ∉ solid (island U (closedBall a r) D) := by
    intro f
    have H := f (fun z ↦ z-a) (differentiable_id.sub (differentiable_const _))
      (d-2*D+D) (by linarith only [q,v,p]) fun _ w ↦ by
        rw [← dist_eq_norm]
        exact mem_closedBall.mp (bounded g w)
    rw [← dist_eq_norm,u] at H
    linarith only [p,H]
  obtain ⟨S,k,b,m,j,z,o⟩ := enclose p q (by linarith only [v,p]) u h g e
  exact t S k b m (j.trans (closedBall_subset_closedBall (by linarith only [p]))) z o

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
