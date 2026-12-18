module

public import MandelbrotArea.MarkedSchwarz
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
# A rival center forces a large dynamical derivative on this branch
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

open Carve.Clearance

public theorem encounter (h : Based a R n g) (v : D ≤ windowRadius R)
    (d : 10^120 * dist x a < D) (b : x ≠ a) (l : i ≤ n) (e : critical i x = 0) :
    D ≤ 10^120 * dist x a * phaseValue x n (g x) := by
  have p := dist_pos.mpr b
  have m : x ∈ ball a D := mem_ball.mpr (by linarith)
  have y := ball_subset_ball v m
  have f : g x ≠ x := fun j ↦ b (h.unique y j).symm
  have z := dist_pos.mpr f.symm
  have o := p.trans (mem_ball.mp m)
  let r := Real.sqrt (D * dist x (g x) / (10^120 * dist x a))
  have r₀ : 0 < r := by unfold r; positivity
  have w : r^2 * (10^120 * dist x a) = D * dist x (g x) := by
    unfold r
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ (by positivity)]
  have t := h.pull.ends x (window_sub h.pos y)
  have k : Approach x (g x) n r := by
    refine ⟨r₀,?_,?_,by rw [t,norm_zero];exact r₀⟩
    · rw [dist_comm]
      apply le_of_mul_le_mul_right _ p
      linarith only [w,mul_lt_mul_of_pos_right d z,mul_pos (sq_pos_of_pos r₀) p]
    intro j u
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _)
    apply le_of_mul_le_mul_right _ p
    linarith only [h.schwarz v m u,w]
  rw [critical_eq] at e
  have a' : Preimages.Earlier x n x ∨ ((quad x)^[n] x = 0 ∧ g x ≠ x) := by
    rcases l.eq_or_lt with rfl|q
    · exact .inr ⟨e,f⟩
    exact .inl ⟨_,q,e⟩
  have j := k.separates t a'
  rw [dist_comm] at j
  have s := pow_le_pow_left₀ r₀.le (show r ≤ _ from (by linarith only [r₀,j] :
    r ≤ ‖mulAt x (g x) n‖ * dist x (g x))) 2
  change D ≤ 10^120 * dist x a * (‖mulAt x (g x) n‖^2 * ‖x-g x‖)
  rw [← dist_eq_norm]
  apply le_of_mul_le_mul_right _ z
  linarith only [w,mul_le_mul_of_nonneg_right s p.le]

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
