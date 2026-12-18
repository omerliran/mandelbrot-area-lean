module

public import MandelbrotArea.ShiftClearance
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
# Refining an edge at the next dyadic scale

There is enough clearance to subdivide every transported edge into
the same number of pieces. The terminal edge can also be added.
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

@[expose] public def pieces (m : ℕ) := 2^(m+m+4)

public lemma room (m : ℕ) :
    scale m / 4 ≤ (2:ℝ)^(m+m+4)*(unit (m+1)/16) := by
  rw [unit_succ,unit,pow_add,pow_add]
  unfold scale
  field_simp
  norm_num

namespace Hop
variable (h : Hop S b x m R)
include h

public lemma tube (d : Clear S b m w) (s : Shift S b x w z)
    (l : 4*dist z u ≤ scale m)
    (q : ∀ Z ∈ S, Z ≠ 0 → 100*dist z u ≤ 2*dist w (Z b)+8*unit m) :
    Clear S x (m+1) u := by
  have a : ‖u‖ ≤ 2*scale m := by
    have t := dist_triangle u z w
    have r := dist_triangle u w 0
    rw [dist_zero_right,dist_zero_right] at r
    rw [dist_comm u z] at t
    linarith only [t,d.size,h.offset d s,l,r,scale_pos m]
  refine ⟨by rwa [scale_succ],fun Z k f ↦ ?_⟩
  rw [unit_succ]
  rcases le_total (‖Z x‖) (4*scale m) with v|v
  · linarith only [h.obstacle d s k v,q _ k f,d.away _ k f,
      dist_triangle z u (Z x),unit_pos m]
  have r := dist_triangle (Z x) u 0
  rw [dist_zero_right,dist_zero_right,dist_comm] at r
  linarith only [v,r,a,unit_small m,scale_pos m]

public lemma subdivide (d : Clear S b m w) (s : Shift S b x w z)
    (l : 4*dist z u ≤ scale m)
    (q : ∀ Z ∈ S, Z ≠ 0 → 100*dist z u ≤ 2*dist w (Z b)+8*unit m) :
    Walk (Clear S x (m+1)) (unit (m+1)/16) z u (pieces m) := by
  apply Walk.segment (show dist z u ≤ (2:ℝ)^(m+m+4)*(unit (m+1)/16) from
    le_trans (by linarith only [l]) (room m))
  intro y t
  have a := dist_nonneg (x:=y) (y:=u)
  exact h.tube d s (by linarith only [t,a,l])
    (fun Z k f ↦ by linarith only [t,a,q _ k f])

public lemma advance (d : Clear S b m w) (s : Shift S b x w z) :
    Clear S x (m+1) z := by
  apply h.tube d s
  · rw [dist_self]; linarith only [scale_pos m]
  intro Z _ _
  rw [dist_self]
  have := unit_pos m
  rw [mul_zero]
  positivity

end Hop

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
