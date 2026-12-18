module

public import MandelbrotArea.RescaleSuffixTubeLeast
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
# Path estimates when the discarded values exceed a tangent-dependent threshold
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

public lemma restrict (g : Retreat.Clear c k r T η S) (l : j ≤ k) :
    Retreat.Clear c j r T η S := by
  refine ⟨g.base,g.conn,?_⟩
  intro z u
  refine ⟨(g.clean u).1,?_⟩
  rintro y ⟨i,m,v⟩
  exact (g.clean u).2 y ⟨i,m.trans_le l,v⟩

/-- Neither the distortion nor its threshold depends on the discarded
length. There is no upper bound on the return radius. -/
public theorem range (b : 1 ≤ B) (t : 1 ≤ T) (q : 0 < η) (u : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c x : ℂ} {n k : ℕ} {r d : ℝ} {S : Set ℂ},
      c ∉ attracting → Shielded c n B → r = ‖critical n c‖ →
      16*Gap.price*(C*r^2*‖dyn c n‖) < d → Excursion c n k d →
      Retreat.Clear c k r T η S → x ∈ solid S →
      dist ((quad c)^[n] x) (critical n c) ≤ C*r^2*‖dyn c n‖ := by
  obtain ⟨A,_,H⟩ := least b
  obtain ⟨M,v,F⟩ := injective b A t q u
  obtain ⟨C,o,J⟩ := Retreat.movement T v
  refine ⟨2*C,by positivity,?_⟩
  rintro c x n k _ d S s h rfl p e l m
  obtain ⟨j,I,W,D⟩ := H s h e
  have g := restrict l I
  have U := sq_pos_of_pos D.pos
  have G : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  rw [dist_eq_norm]
  apply m (fun z ↦ (quad c)^[n] z-critical n c) (G.sub (differentiable_const _)) _
    (by positivity)
  intro z y
  have a := Gap.price_pos
  have b₀ : 0 < d := lt_of_le_of_lt (by positivity) p
  rw [← dist_eq_norm,mul_assoc 2 C]
  refine through s b₀ W (by positivity) (by linarith only [p]) ?_
  have I (w) (L : w ∈ S) (i : w ≠ c) :
      InjOn ((quad c)^[j]) (ball w (‖critical n c‖^2/M)) :=
    F D s i ((PhaseHull.cross g.conn g.base L (by positivity)).mono g.clean)
  have Q := J (iterate_entire c j) U g.conn g.base y (fun _ l ↦ (g.clean l).1) I
  rw [← critical_eq,(state c c j).2.deriv] at Q
  exact Q

end SuffixTube

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
