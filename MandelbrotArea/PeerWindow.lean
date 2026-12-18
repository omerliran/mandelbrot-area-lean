module

public import MandelbrotArea.PeerSeparation
public import MandelbrotArea.ShapeLinear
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
Clearance at shorter periods suffices for a round neighborhood of prescribed multiplier radius.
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
namespace Peers
variable {h F : ℂ → ℂ} {d M T : ℝ}

open Shape
variable {ε : ℝ}

public theorem window (u : 0 < B) (p : 0 < R)
    (w : clear (central H).val R (period H-1)) (t : buffer (8*B) ≤ R*jac H) :
    Shape.Window H (B/jac H) := by
  have d := jac_pos H
  have j : 0 < 8*B := by positivity
  have k : 8*(B/jac H) ≤ R := by
    rw [← mul_div_assoc,div_le_iff₀ d]
    exact (buffer_large j).le.trans t
  refine ⟨mem_ball_self (by positivity),fun _ v ↦ w _ (ball_subset_ball k v),
    (central_hit H).hit,?_⟩
  intro x y e
  apply same_period j p w t _ e
  rw [← le_div_iff₀ d,mul_div_assoc]
  exact (mem_ball.mp y).le

public theorem linear (p : 0 < ε) (q : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {H : ↑components} {R : ℝ},
      clear (central H).val R (period H-1) → B ≤ R*jac H →
      ∀ x, ‖Shape.coord H x‖ ≤ L → ‖dyn x (period H)-Shape.coord H x‖ ≤ ε := by
  obtain ⟨K,y,_,h⟩ := Shape.linear p q
  have d : 0 < K := by linarith
  refine ⟨buffer (8*K),lt_trans (by positivity) (buffer_large (by positivity)),?_⟩
  intro H R u w
  have v : 0 < R := pos_of_mul_pos_left ((lt_trans (by positivity)
    (buffer_large (by positivity : 0 < 8*K))).trans_le w) (jac_pos H).le
  exact h (window d v u w) (by rw [div_mul_cancel₀ _ (jac_pos H).ne'])

end Peers

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
