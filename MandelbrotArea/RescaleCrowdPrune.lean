module

public import MandelbrotArea.RescaleClusterTest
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
# Remove all isolated points from a crossing chain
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

namespace Crowd
open Ramified.Landing.FullPull.Gap ClusterPath
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

@[expose] public def paired (U : Set ℂ) (ε : ℝ) (x : ℂ) :=
  ∃ y ∈ U, y ≠ x ∧ dist x y ≤ ε

public lemma prune (h : ∀ x ∈ U, paired U ε x → x ∈ V)
    (w : Joins U S ε x) :
    Joins V S ε x ∨ (x ∈ U ∧ ¬paired U ε x ∧ ∃ z ∈ S, dist z x ≤ ε) := by
  induction w with
  | start t => exact Or.inl (.start t)
  | @next x y g o e ih =>
    rcases eq_or_ne x y with rfl|j
    · exact ih
    have m : x ∈ S ∨ x ∈ U := by cases g with
      | start s => exact Or.inl s
      | next _ b _ => exact Or.inr b
    rcases ih with l|⟨t,v,_⟩
    · by_cases b : paired U ε y
      · exact Or.inl (l.next (h y o b) e)
      exact Or.inr ⟨o,b,x,m.resolve_right (fun t ↦ b ⟨x,t,j,by rwa [dist_comm]⟩),e⟩
    exact False.elim (v ⟨y,o,j.symm,e⟩)

public theorem retain (b : r + 2*ε ≤ d) (p : 0 ≤ ε)
    (h : ∀ x ∈ U, paired U ε x → x ∈ V) (u : Crosses U a r d ε) :
    Crosses V a r d ε := by
  obtain ⟨x,_,j,z⟩ := u
  have G (x) (t : x ∈ U ∩ closedBall a d) (g : paired (U ∩ closedBall a d) ε x) :
      x ∈ V ∩ closedBall a d := by
    obtain ⟨y,n,o,l⟩ := g
    exact ⟨h _ t.1 ⟨y,n.1,o,l⟩,t.2⟩
  rcases prune G j with J|⟨_,_,y,e,l⟩
  · refine ⟨x,?_,J,z⟩
    cases J with
    | start w => linarith only [p,b,z,mem_closedBall.mp w]
    | next _ v _ => exact v
  linarith only [dist_triangle x y a,dist_comm x y,l,mem_closedBall.mp e,b,z]

end Crowd

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
