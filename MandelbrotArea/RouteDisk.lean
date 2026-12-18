module

public import MandelbrotArea.PhaseRoute
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Local lower estimates and uniqueness of a nearby contact
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Preimages
namespace Route

@[expose] public def factor (L B : ℝ) := 10^121 * B / low (L+12)

public lemma factor_pos (l : 0 ≤ L) (b : 1 ≤ B) : 0 < factor L B := by
  have := (low_limits (by linarith : 0 ≤ L+12)).1
  have := one_pos.trans_le b
  unfold factor
  positivity

namespace Site

variable (h : Site c x g n D L B)
include h

public lemma floor (l : 0 ≤ L) (m : z ∈ closedBall x (12*D))
    (e : ∀ w ∈ ball z D, g w ≠ w) :
    1 ≤ factor L B * ‖phaseMap g n z‖ := by
  have p := h.pos
  have a : dist c z ≤ (L+12)*D := by
    linarith only [h.distance,dist_triangle_right c z x,mem_closedBall.mp m]
  have s : ball z D ⊆ ball x (16*D) :=
    ball_subset_ball' (by linarith only [p,mem_closedBall.mp m])
  have b : ball z D ⊆ ball x (reach*D) :=
    s.trans (ball_subset_ball (by linarith only [p,width p]))
  exact Marked.phase_floor_ball h.ref (by linarith : 0 ≤ L+12) p a (restrict h.pull b)
    h.one (fun _ u ↦ h.near _ (s u)) e

public lemma anchor (m : a ∈ ball x (3*D)) (e : g a = a) :
    Marked.Based a (16*D) n g := by
  have b : ball a (16*D) ⊆ ball x (reach*D) :=
    ball_subset_ball' (by linarith only [h.pos,mem_ball.mp m,width h.pos])
  exact ⟨by linarith only [h.pos],by linarith only [width h.pos,h.unit,h.pos],
    restrict h.pull b,e⟩

public lemma sole (m : a ∈ ball x (3*D)) (e : g a = a)
    (u : z ∈ ball a (16*D)) (t : g z = z) : a = z := by
  have p := h.pos
  have w := based p h.unit h.pull (a:=a)
    (by linarith only [p,mem_ball.mp m]) e
  exact w.unique (mem_ball.mpr (by linarith only [margin p,mem_ball.mp u,p])) t

public lemma edge (l : 0 ≤ L) (m : a ∈ ball x (3*D)) (e : g a = a)
    (u : z ∈ sphere a (8*D)) : 1 ≤ factor L B * ‖phaseMap g n z‖ := by
  have d := mem_sphere.mp u
  have p := h.pos
  refine h.floor l (mem_closedBall.mpr (by
    linarith only [dist_triangle z a x,p,mem_ball.mp m,d])) ?_
  intro w v t
  have y : w ∈ ball a (16*D) :=
    mem_ball.mpr (by linarith only [dist_triangle w z a,p,mem_ball.mp v,d])
  have r := h.sole m e y t
  rw [← r,mem_ball,dist_comm] at v
  linarith only [d,p,v]

end Site

end Route

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
