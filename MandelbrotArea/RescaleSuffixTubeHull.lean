module

public import MandelbrotArea.RescaleSuffixTubeThrough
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
# Path estimates with clearance only before the last return below a square-root threshold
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

namespace SuffixTube
open Ramified Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap Univalent
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- The threshold on the return radius and the distortion constant are
both independent of the length of the final excursion. -/
public theorem reached (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ {c x : ℂ} {n k : ℕ} {r d : ℝ} {S : Set ℂ},
      c ∈ exceptional → Shielded c n B → r = ‖critical n c‖ →
      0 < d → r ≤ d^2 → Excursion c n k d → r ≤ R →
      Retreat.Clear c k r T η S → x ∈ solid S →
      dist ((quad c)^[n] x) (critical n c) ≤ C*r^2*‖dyn c n‖ := by
  obtain ⟨A,_,H⟩ := control b
  obtain ⟨M,v,F⟩ := injective b A t q u
  obtain ⟨C,o,J⟩ := Retreat.movement T v
  obtain ⟨R,j,W⟩ := uniform b o
  refine ⟨2*C,R,by positivity,j,?_⟩
  rintro c x n k _ d S s h rfl p a e l g m
  have D := H s h p a e
  have U := sq_pos_of_pos D.pos
  have G : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  rw [dist_eq_norm]
  apply m (fun z ↦ (quad c)^[n] z-critical n c) (G.sub (differentiable_const _)) _
    (by positivity)
  intro z y
  rw [← dist_eq_norm]
  apply W s.2 h p a e l
  have I (w) (L : w ∈ S) (i : w ≠ c) :
      InjOn ((quad c)^[k]) (ball w (‖critical n c‖^2/M)) :=
    F D s.2 i ((PhaseHull.cross g.conn g.base L (by positivity)).mono g.clean)
  have Q := J (iterate_entire c k) U g.conn g.base y (fun _ l ↦ (g.clean l).1) I
  rw [← critical_eq,(state c c k).2.deriv] at Q
  exact Q

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
