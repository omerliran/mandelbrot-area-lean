module

public import MandelbrotArea.ClosestShift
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
# Clearance along transported edges

When two neighboring vertices use different closest marks, the
difference of the two translations is controlled on the scale
of the local clearance, even if the marks are extremely close.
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

namespace Hop
variable (h : Hop S b x m R)
include h

public lemma obstacle (d : Clear S b m w) (s : Shift S b x w z)
    (k : Z ∈ S) (p : ‖Z x‖ ≤ 4*scale m) :
    98*dist w (Z b) ≤ 100*dist z (Z x) + unit m := by
  obtain ⟨Y,y,u,rfl⟩ := s.marked
  have l := h.pair y k (.inl (picked d (u _ h.src.zero))) (.inr p)
  have t := dist_triangle_left (Y b) (Z b) w
  have a := dist_triangle (w+(Y x-Y b)) (Z x) (Z b+(Y x-Y b))
  rw [dist_add_right] at a
  have e : dist (Z x) (Z b+(Y x-Y b)) = dist (Y x-Y b) (Z x-Z b) := by
    rw [dist_comm,dist_eq_norm,dist_eq_norm]
    congr 1
    ring
  rw [e] at a
  unfold unit
  linarith only [a,l,t,u _ k]

public lemma edge (d : Clear S b m w) (s : Shift S b x w z)
    (f : Clear S b m v) (e : Shift S b x v u) (t : dist w v ≤ unit m/16)
    (k : Z ∈ S) :
    100*dist z u ≤ 2*dist w (Z b)+8*unit m := by
  obtain ⟨Y,y,q,rfl⟩ := s.marked
  obtain ⟨V,j,l,rfl⟩ := e.marked
  have o := h.pair y j (.inl (picked d (q _ h.src.zero))) (.inl (picked f (l _ h.src.zero)))
  have a := dist_triangle (Y b) w (V b)
  have b' := dist_triangle w v (V b)
  rw [dist_comm _ w] at a
  have r := dist_triangle v w (Z b)
  rw [dist_comm v w] at r
  have i := dist_add_add_le w (Y x-Y b) v (V x-V b)
  change 100*dist (Y x-Y b) (V x-V b) ≤ _ + unit m at o
  linarith only [o,a,b',r,i,t,q _ k,l _ k,unit_pos m]

public lemma edge_size (d : Clear S b m w) (s : Shift S b x w z)
    (f : Clear S b m v) (e : Shift S b x v u) (t : dist w v ≤ unit m/16) :
    4*dist z u ≤ scale m := by
  have k := dist_triangle z w u
  have l := dist_triangle_right w u v
  linarith only [k,l,t,h.offset d s,h.offset f e,unit_small m,scale_pos m]

end Hop

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
