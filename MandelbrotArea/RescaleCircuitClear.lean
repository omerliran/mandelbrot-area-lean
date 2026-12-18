module

public import MandelbrotArea.RescaleCircuitEarlier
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
# Failure of coverage rules out all same-period hits on a corridor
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public theorem quiet (s : c ∉ attracting) (f : ¬Ample c) (m : ℕ) (b : 1 ≤ A) :
    ∀ᶠ n in atTop, ∀ {D : ℝ} {z : ℂ}, 0 < D → Route.reach*(8*D) ≤ 2 →
      Rigidity.phaseValue c n (quad c z) ≤ (4*A)^2 → freeWalk c z n D m := by
  have a := one_pos.trans_le b
  have G (i : ℕ) : ∀ᶠ n in atTop, ¬∃ D : ℝ, 0 < D ∧ Route.reach*D ≤ 2 ∧
      ∃ z, Route.Walk n D i c z ∧ Rigidity.phaseValue c n z ≤ (4*A)^2 :=
    not_frequently.mp fun h ↦ f (Route.coverage i (by positivity) s h)
  filter_upwards [(eventually_all_finite (finite_Iic m)).mpr
    (fun i _ ↦ G i)] with n w
  intro D z p u k i d t
  exact w i d ⟨8*D,by positivity,u,_,t,k⟩

public lemma width_small (s : c ∈ MandelbrotArea.M) (p : 0 < n) (w : clear c (width D) n) :
    Route.reach*(8*D) ≤ 2 := by
  have a : ‖c‖ ≤ 2 := critical_bound s 0
  have d : width D ≤ ‖c‖ := le_of_not_gt fun l ↦
    w 0 (mem_ball.mpr (by rwa [dist_zero_left])) 0 p rfl
  unfold width at d
  linarith

public theorem enlarge (l : 1 ≤ L) (b : 1 ≤ A) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n B →
      ∀ {D : ℝ} {S : Set ℂ}, 0 < D → IsPreconnected S → c ∈ S →
        S ⊆ closedBall c (L*D) → (∀ y ∈ S, clear y (width D) n) →
        ∀ y ∈ S, clear y D (n+1) := by
  have a : 1 ≤ 200*A := by linarith only [b]
  obtain ⟨m,g⟩ := reach L
  obtain ⟨T,t,H⟩ := earlier l a (m+1)
  have u : 1 ≤ T := a.trans t
  obtain ⟨U,v,F⟩ := H (8000*T) (by linarith only [u])
  have k : 1 ≤ U := by linarith only [v,u]
  refine ⟨max 8000 (100*U),by linarith only [le_max_left (8000:ℝ) (100*U)],?_⟩
  intro c s f
  filter_upwards [quiet s.2 f (m+1) a,eventually_gt_atTop (0:ℕ)] with n N o
  intro w h D S p E j X r y d x q i e
  obtain ⟨z,Z,_⟩ := Branch.mark s.2 b w k h
  have R := N p (width_small s.1 o (r _ j)) (phase a (by linarith only [v,t]) Z)
  have G : linked S D c (m+1) x :=
    Or.inr ⟨y,d,by rw [dist_comm]; exact (mem_ball.mp q).le,g E j d p X⟩
  obtain ⟨x',W,_⟩ := F (j:=0) s.2 p X r Z G (by simpa only [zero_add])
  exact (W.good le_rfl le_rfl).free (one_pos.trans_le u) W.nonzero W.ends _ e

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
