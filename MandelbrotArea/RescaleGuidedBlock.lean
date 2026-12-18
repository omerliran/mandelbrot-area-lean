module

public import MandelbrotArea.RescalePrefixBarrier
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
# Center distance comparison through a guided return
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

open Ramified.Landing.FullPull.Gap

@[expose] public def turnCost (η : ℝ) :=
  1 + 1024*Univalent.stretch (1-η)^2/η^3

@[expose] public def blockCost (η : ℝ) :=
  2 + 16*scaleCost*Univalent.stretch (1-η)^2*turnCost η

public lemma turn_one (p : 0 < η) : 1 ≤ turnCost η :=
  le_add_of_nonneg_right (by positivity)

public lemma block_two (p : 0 < η) : 2 ≤ blockCost η := by
  have u := zero_le_one.trans (turn_one p)
  have v := zero_le_one.trans scale_one
  exact le_add_of_nonneg_right (by positivity)

public lemma turn (h : Guided c n k b η)
    (e : k+1+j < n) (t : (quad c)^[j] z = 0) :
    dist z c ≤ turnCost η*dist (critical (k+1) c) z := by
  have u := dist_triangle z (critical (k+1) c) c
  rw [square_distance,dist_comm z (critical (k+1) c)] at u
  rw [turnCost,add_mul,one_mul,div_mul_eq_mul_div]
  have p := h.small
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  have X := guided_distance h e t
  linarith only [mul_le_mul_of_nonneg_right u (pow_pos p 3).le,
    mul_le_mul_of_nonneg_right (guided_square h) (pow_pos p 3).le,
    mul_le_mul_of_nonneg_left X (sq_nonneg (Univalent.stretch (1-η)))]

/-- Both pieces have length at most m+1. The first piece is the
selected return, the end of the second is inside its inverse chart. -/
public theorem through (s : c ∉ attracting) (h : Guided c n k b η)
    (l : k ≤ m) (q : j ≤ m) (e : k+1+j < n) (g : m < n)
    (p : 0 < R) (w : clear c R (m+1))
    (v : critical (k+1+j) a = 0) :
    R ≤ blockCost η * dist a c := by
  have o := h.small
  have K := h.pos
  by_cases U : a ∈ ball c (R/2)
  · obtain ⟨z,t,H⟩ := split s p w l q U v (guided_clearance h g)
    have X := guided_distance h e t
    have d : 0 < dist (critical (k+1) c) z := by
      linarith only [X,show 0 < η^3*b^2 by positivity]
    have y := mul_le_mul (guided_square h) (turn h e t) dist_nonneg
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have u := zero_le_one.trans scale_one
    apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos K) d)
    rw [blockCost]
    linarith only [H,mul_le_mul_of_nonneg_left y
      (show 0 ≤ scaleCost*dist a c by positivity),
      show 0 ≤ dist a c*b^2*dist (critical (k+1) c) z by positivity]
  rw [mem_ball,not_lt] at U
  linarith only [U,mul_le_mul_of_nonneg_right (block_two o) (dist_nonneg (x:=a) (y:=c))]

/-- No period gap or derivative bound in parameter space is assumed.
The length of the block under control is k+1, or the entire remaining
time before the given univalent chart ends. -/
public theorem block (s : c ∉ attracting) (h : Guided c n k b η)
    (l : k ≤ m) (g : m < n) (d : p < n) (e : p ≤ k+1+m) :
    proximity c m ≤ blockCost η * proximity c p := by
  have B := block_two h.small
  have W : 1 ≤ blockCost η := by linarith only [B]
  let H := closest c p
  have E : period H ≤ p+1 := (closest_spec c p).1
  by_cases q : period H ≤ m+1
  · have u : proximity c m ≤ proximity c p := (closest_spec c m).2 H q
    exact u.trans (le_mul_of_one_le_left (proximity_pos s p).le W)
  let j := period H-(k+2)
  have X : k+1+j = period H-1 := by unfold j;omega
  have v : critical (k+1+j) (central H).val = 0 := by
    rw [X]
    exact (central_hit H).hit
  have F := through s h l (by unfold j;omega : j ≤ m) (by omega) g
    (proximity_pos s m) (gap_clear c m) v
  rw [dist_comm] at F
  exact F

/-- A uniform bound on the cumulative distance change in two pieces. -/
public theorem block_end (s : c ∉ attracting) (h : Guided c n k b η) :
    proximity c (max k (n-k-2)) ≤ blockCost η * proximity c (n-1) := by
  have l := h.short
  exact block s h (by omega) (by omega) (by omega) (by omega)

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
