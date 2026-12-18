module

public import MandelbrotArea.DoubleConflict
public import MandelbrotArea.FourthCoverage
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
Center spacing using only one later period

The estimate is independent of the number of centers of the same
period. Among all higher periods it only tests the double.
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

open LevelLog Schottky
open Complex (exp)
namespace Double
variable {h F : ℂ → ℂ} {d M : ℝ}

@[expose] public def cost := 4*cutoff

public lemma cost_pos : 0 < cost := by unfold cost; linarith only [threshold]

public theorem gap (p : 0 < R) (u : clear a R n) (hit : critical n a = 0)
    (v : ∀ G : ↑components, period G = 2*(n+1) → (central G).val ∉ ball a R) :
    R * ‖centerDerivative a n‖ ≤ cost := by
  obtain ⟨g,f,s⟩ := make (half_pos p) (by rw [show 2*(R/2) = R by ring]; exact u) hit
    (by rw [show 2*(R/2) = R by ring]; exact v)
  simpa only [cost,show 2*(R/2) = R by ring] using s.bound

@[expose] public def Adjacent (H G : ↑components) : Prop :=
  period G < period H ∨ period G = 2*period H

@[expose] public def Spaced (H : ↑components) (R : ℝ) :=
  ∀ G : ↑components, Adjacent H G → R ≤ dist (central G).val (central H).val

public lemma Spaced.bound (h : Spaced H R) (p : 0 < R) : R*jac H ≤ cost := by
  have m := Nat.sub_add_cancel (period_pos H)
  refine gap p ?_ (central_hit H).hit ?_
  · intro x t i l b
    obtain ⟨G,rfl,d⟩ := LocalSize.hit b
    have y := Nat.le_of_dvd (Nat.succ_pos i) d
    exact (mem_ball.mp t).not_ge (h G (Or.inl (by omega)))
  · intro G k v
    exact (mem_ball.mp v).not_ge (h G (Or.inr (by rwa [m] at k)))

public theorem witness (H : ↑components) :
    ∃ G : ↑components, (period G < period H ∨ period G = 2*period H) ∧
      dist (central G).val (central H).val * jac H < cost+1 := by
  have v := jac_pos H
  have k := cost_pos
  by_contra! y
  have b : Spaced H ((cost+1)/jac H) := fun G h ↦ (div_le_iff₀ v).mpr (y G h)
  have t := b.bound (by positivity)
  rw [div_mul_cancel₀ _ v.ne'] at t
  linarith

end Double

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
