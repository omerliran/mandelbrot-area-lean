module

public import MandelbrotArea.RescaleRetreatMove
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
# Motion on a set cleared only of strictly earlier roots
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

/-- Clearance through depth n-1. The terminal roots of order n
are allowed to lie on the set. -/
public structure Clear (c : ℂ) (n : ℕ) (r T η : ℝ) (S : Set ℂ) : Prop where
  base : c ∈ S
  conn : IsPreconnected S
  clean : S ⊆ PhaseTube.region c n T η (r^2)

public theorem reached (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      Clear c n r T η S → x ∈ solid S →
      dist ((quad c)^[n] x) (critical n c) ≤ C*r^2*‖dyn c n‖ := by
  obtain ⟨M,v,F⟩ := PhaseTube.injective b 1 t q u
  obtain ⟨C,o,H⟩ := movement T v
  refine ⟨C,o,?_⟩
  rintro c x n _ S s w rfl g e
  have d := PhaseHull.standard s b w
  have G : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  rw [dist_eq_norm]
  apply e (fun z ↦ (quad c)^[n] z-critical n c) (G.sub (differentiable_const _)) _
    (by positivity)
  intro z m
  have A (y) (l : y ∈ S) (i : y ≠ c) : InjOn ((quad c)^[n]) (ball y (‖critical n c‖^2/M)) :=
    F d s i ((PhaseHull.cross g.conn g.base l (by have := d.pos; positivity)).mono g.clean)
  have Q := H (iterate_entire c n) d.pos g.conn g.base m (fun _ j ↦ (g.clean j).1) A
  rw [← critical_eq,(state c c n).2.deriv,dist_eq_norm] at Q
  exact Q

public lemma Clear.enlarge (g : Clear c n r T η S) (e : z ∈ S) (q : 0 < η) (u : η ≤ 1) (p : 0 < r) :
    Clear c n r (T+1) (η/2) (S ∪ closedBall z (η/2*r^2)) := by
  have d := sq_pos_of_pos p
  refine ⟨Or.inl g.base,g.conn.union z e (mem_closedBall_self (by positivity))
    (convex_closedBall z _).isPreconnected,?_⟩
  rintro y (m|m)
  · exact PhaseTube.enlarge u d (g.clean m) (by rw [dist_self];positivity)
  exact PhaseTube.enlarge u d (g.clean e) (mem_closedBall.mp m)

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
