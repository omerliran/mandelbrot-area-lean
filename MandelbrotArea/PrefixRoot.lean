module

public import MandelbrotArea.PrefixMotion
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
# Existence and uniqueness of the nearby preimage of smaller depth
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

namespace Marked
open Carve

public structure Chosen (c x y : ℂ) (j : ℕ) (r : ℝ) : Prop where
  hit : (quad c)^[j] y = 0
  small : dist y x * ‖mulAt c x j‖ < 8*r

namespace Prefix
variable (h : Prefix c x j r)
include h

public theorem choose : ∃ y, Chosen c x y j r := by
  obtain ⟨g,d,e⟩ := h.approach.inverse
  have b : 8*dist 0 ((quad c)^[j] x) < 10^12*r := by
    rw [dist_zero_left]
    linarith only [h.pos,h.finish]
  have t := (physical_growth (d.ana.mono h.end_disk) (d.inj.mono h.end_disk) b).1
  have q := congrArg norm (d.derivative (h.end_disk (mem_ball_self h.approach.pos)))
  rw [e,norm_mul,norm_one] at q
  change ‖mulAt c x j‖ * _ = _ at q
  rw [e,dist_zero_left] at t
  refine ⟨g 0,d.inv _ (mem_ball_self d.pos),?_⟩
  linarith only [mul_le_mul_of_nonneg_right t (norm_nonneg (mulAt c x j)),h.finish,h.pos,
    congrArg (‖(quad c)^[j] x‖ * ·) q]

public theorem unique (a : Chosen c x y j r) (b : Chosen c x z j r) : y = z := by
  have d := h.injective le_rfl (R:=10^11*r/‖mulAt c x j‖) (div_mul_cancel₀ _ h.regular.ne').le
  apply d _ _ (a.hit.trans b.hit.symm)
  · exact mem_ball.mpr ((lt_div_iff₀ h.regular).mpr (by linarith only [a.small,h.pos]))
  · exact mem_ball.mpr ((lt_div_iff₀ h.regular).mpr (by linarith only [b.small,h.pos]))

public lemma far_chosen (a : Chosen c x y j r) (l : i < j) :
    10^74*r ≤ ‖(quad c)^[i] y‖ :=
  h.prior l (by linarith only [a.small,h.pos])

public lemma near_chosen (a : Chosen c x y j r) (big : 10^6 < r * ‖mulAt c x j‖) :
    10^4 * dist y x < r^2 := by
  apply lt_of_mul_lt_mul_right _ (norm_nonneg (mulAt c x j))
  linarith only [mul_lt_mul_of_pos_left big h.pos,a.small,h.pos]

end Prefix

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
