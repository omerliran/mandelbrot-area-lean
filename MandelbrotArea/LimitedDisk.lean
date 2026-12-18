module

public import MandelbrotArea.LimitedOmission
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
Interior control for finitely many crossings without an anchor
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

@[expose] public def localCost (q : ℕ) (B : ℝ) := max (cost 4 B) (ceiling 6 q)

public lemma localCost_one (u : 1 ≤ B) (q : ℕ) : 1 ≤ localCost q B :=
  (cost_one u 4).trans (le_max_left _ _)

public theorem Limited.local_bound (h : Limited f b R q) (t : 0 < R)
    (l : dist z b ≤ R/2) (k : 1 ≤ B) (m : ‖f b‖ ≤ B) : ‖f z‖ ≤ localCost q B := by
  by_cases v : ∃ a ∈ ball b (3*R/4), f a = 1
  · obtain ⟨a,p,e⟩ := v
    have d : Core b R (3*R/4) (R/4) 6 := ⟨by positivity,by linarith,by linarith⟩
    exact (h.bound d (ball_subset_closedBall p) e (mem_closedBall.mpr
      (by linarith only [l,t] : dist z b ≤ 3*R/4))).trans (le_max_right _ _)
  have s : ball b (3*R/4) ⊆ ball b R := ball_subset_ball (by linarith)
  have o : Omits f b (3*R/4) :=
    ⟨h.ana.mono s,fun _ u ↦ h.nz _ (s u),fun x u e ↦ v ⟨x,u,e⟩⟩
  have d : Core b (3*R/4) (R/2) (R/4) 4 := ⟨by positivity,by linarith,by linarith⟩
  exact (d.apply (mem_closedBall_self (half_pos t).le) (mem_closedBall.mpr l) o k m).trans
    (le_max_left _ _)

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
