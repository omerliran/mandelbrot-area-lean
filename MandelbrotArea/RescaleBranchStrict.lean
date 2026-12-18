module

public import MandelbrotArea.RescaleBranchChart
public import MandelbrotArea.RamifiedPost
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
# Derivative and orbit improvement at the edge of the phase conditions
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

namespace Branch
open Powers
variable {C L : ℝ}

namespace Good
variable (h : Good c z n C)
include h

public lemma weight (p : 0 < ‖z‖) (d : 0 < C) :
    ‖dyn c n‖ * ‖z‖ ≤ ‖mulAt c z (n+1)‖ ∧ ‖mulAt c z (n+1)‖ ≤ 4*C := by
  obtain ⟨r,H,q⟩ := h.chart p d
  have w : dist (quad c z) c < r := by
    rw [dist_comm,Ramified.offset_sq]
    linarith only [q,sq_pos_of_pos p]
  have j := Shape.slow_deriv (ε:=1/2) H w (by
    rw [dist_comm,Ramified.offset_sq]
    linarith only [q,sq_nonneg ‖z‖])
  rw [norm_sub_rev] at j
  have t : ‖dyn c n‖ ≤ 2*‖mulAt c (quad c z) n‖ := by
    linarith only [j,norm_sub_norm_le (dyn c n) (mulAt c (quad c z) n)]
  rw [Ramified.first_weight]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right t p.le]
  linarith only [mul_le_mul_of_nonneg_right (H.move le_rfl (mem_closedBall.mpr w.le)).2 p.le,
    h.derivative]

public lemma last_small (p : 0 < ‖z‖) (d : 0 < C) (u : (quad c)^[n+1] z = 0) :
    ‖critical n c‖ ≤ 2*‖mulAt c z (n+1)‖*‖z‖ := by
  obtain ⟨r,H,q⟩ := h.chart p d
  have w : dist (quad c z) c ≤ r := by
    rw [dist_comm,Ramified.offset_sq]
    linarith only [q,sq_nonneg ‖z‖]
  have j := (physical_growth (z:=quad c z) ((iterate_entire c n).mono (subset_univ _))
    (H.injective le_rfl) (by linarith only [w,H.radius])).1
  rw [← iterate_succ_apply,u,dist_zero_left,← critical_eq,(state _ _ _).2.deriv,
    dist_comm,Ramified.offset_sq] at j
  change ‖critical n c‖ ≤ 2*‖z‖^2*‖dyn c n‖ at j
  linarith only [j,mul_le_mul_of_nonneg_right (h.weight p d).1 p.le]

public lemma strict (p : 0 < ‖z‖) (d : 0 < C) (u : (quad c)^[n+1] z = 0)
    (l : 2*‖mulAt c z (n+1)‖ < C) (s : Spaced c z n (20000*C)) :
    ‖dyn c n‖*‖z‖ < C ∧ ‖critical n c‖ < C*‖z‖ ∧
      ∀ i < n, 8000*C*‖z‖ < ‖critical i c‖ := by
  refine ⟨by linarith only [(h.weight p d).1,l,d],
    (h.last_small p d u).trans_lt (mul_lt_mul_of_pos_right l p),?_⟩
  obtain ⟨r,H,q⟩ := h.chart p d
  intro i k
  have t := s i k
  rw [iterate_succ_apply] at t
  have w : quad c z ∈ closedBall c r := by
    rw [mem_closedBall,dist_comm,Ramified.offset_sq]
    linarith only [q,sq_nonneg ‖z‖]
  linarith only [t,center_upper H k w,mul_pos d p]

end Good

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
