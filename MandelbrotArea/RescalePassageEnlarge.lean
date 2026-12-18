module

public import MandelbrotArea.RescalePassageChain
public import MandelbrotArea.RimReturnGapTubeQuiet
public import MandelbrotArea.RescaleCircuitClear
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
# A shielded return extends clearance by one period throughout a connected set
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

public lemma distance_le (p : 0 < n) (h : clear c D n) :
    D ≤ proximity c (n-1) := by
  have m := (closest_spec c (n-1)).1
  by_contra! e
  exact h _ (mem_ball.mpr (by rw [dist_comm];exact e)) _ (by omega)
    (central_hit (closest c (n-1))).hit

public theorem enlarge (s : c ∈ exceptional) (f : ¬Ample c) (b : 1 ≤ B) (L : ℝ) :
    ∀ᶠ n in atTop, Shielded c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsPreconnected S → c ∈ S →
        S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y (Circuit.width D) n) →
        ∀ y ∈ S, clear y (2*D) (n+1) := by
  obtain ⟨m,h⟩ := Circuit.reach L
  obtain ⟨K,T,ε,k,_,e,F⟩ := chain m le_rfl 1 one_pos
  obtain ⟨A,a,V⟩ := price k T e b
  have G (i : ℕ) : ∀ᶠ n in atTop, ¬∃ D : ℝ, 0 < D ∧ Route.reach*D ≤ 2 ∧
      ∃ z, Route.Walk n D i c z ∧ Rigidity.phaseValue c n z ≤ A :=
    not_frequently.mp fun H ↦ f (Route.coverage i a s.2 H)
  filter_upwards [(eventually_all_finite (finite_Iic m)).mpr (fun i _ ↦ G i),
    PhaseTube.quiet s f b one_pos,eventually_gt_atTop (0:ℕ)] with n w q o
  intro H D S p g y z r x t
  by_contra u
  have U := F (j:=0) p r t (h g y t p z) (Or.inl u)
  have v := Circuit.width_small s.1 o (r _ y)
  rcases U with U|⟨W,t',i,l,P⟩
  · have j := q H
    rw [Contacts.gain,sub_lt_iff_lt_add,div_lt_iff₀ (proximity_pos s.2 n)] at j
    have i := distance_le o (r _ y)
    have M := Route.width (show 0 < 8*D by positivity)
    unfold Circuit.width at i
    have Y : 2*D ≤ proximity c n := by linarith only [i,j,M,p]
    exact U (fun _ t ↦ gap_clear c n _ (ball_subset_ball Y t))
  rw [zero_add] at l
  exact w i l ⟨8*D,by positivity,v,_,P,V s.2 H t'⟩

end Passage

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
