module

public import MandelbrotArea.RescaleClusterEscape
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
# Chains must extend nearly across the full diameter of the initial disk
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

public lemma Joins.relax (l : Joins U S ε x) (e : ε ≤ δ) : Joins U S δ x := by
  induction l with
  | start m => exact .start m
  | next _ m d ih => exact .next ih m (d.trans e)

public theorem far (p : 0 < ε) (q : 0 ≤ r) (v : r+ε ≤ d)
    (u : dist c a = d) (h : ∀ z ∈ U, d-r ≤ dist z c)
    (t : ∀ S : Set ℂ, IsCompact S → IsPreconnected S → c ∈ S →
      S ⊆ closedBall c (3*d) → (∀ x ∈ S, ∀ z ∈ U, ε/4 ≤ dist x z) → a ∉ solid S) :
    Crosses U a r (2*d-r) ε := by
  let D := ε/4
  have b : 0 < D := by unfold D;positivity
  have H : 2*D ≤ ε := by unfold D;linarith only [p]
  by_contra f
  have g (x) (w : Joins U (closedBall a r) (2*D) x) : dist x a ≤ 2*d-r-ε :=
    ((stop p (by linarith only [p,v] : r+ε ≤ 2*d-r) (w.relax H)).resolve_left f).1
  have e : c ∉ solid (island U (closedBall a r) D) := by
    intro F
    obtain ⟨x,i,j⟩ := opposite (by linarith only [v,q,p] : 0 < d)
      (by linarith only [v,p] : 0 ≤ d-r-ε/2) u
    have W := trap u h F (show x ∈ ball c (d-r-D) from mem_ball.mpr (by unfold D;linarith only [p,i]))
    have A := W (fun z ↦ z-a) (differentiable_id.sub (differentiable_const _))
      (2*d-r-ε+D) (by linarith only [b,q,v,p]) fun _ w ↦ by
        rw [← dist_eq_norm]
        exact mem_closedBall.mp (bounded g w)
    rw [← dist_eq_norm,j] at A
    unfold D at A
    linarith only [p,A]
  obtain ⟨S,k,m,z,o,i,w⟩ := enclose b q (by linarith only [v,H,b]) u h g e
  exact t S k m z (o.trans (closedBall_subset_closedBall (by linarith only [q,b,H]))) i w

end ClusterPath

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
