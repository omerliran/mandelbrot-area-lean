module

public import MandelbrotArea.RescaleMotionRigidity
public import MandelbrotArea.RamifiedTravel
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
# A closed phase condition and its strict improvement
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

/-- A phase condition expressed relative to one marked preimage. -/
public structure Good (c z : ℂ) (n : ℕ) (C : ℝ) : Prop where
  derivative : ‖dyn c n‖ * ‖z‖ ≤ C
  last : ‖critical n c‖ ≤ C * ‖z‖
  earlier : ∀ i < n, 8000*C*‖z‖ ≤ ‖critical i c‖

/-- Separation for the marked orbit alone. -/
@[expose] public def Spaced (c z : ℂ) (n : ℕ) (B : ℝ) :=
  ∀ i < n, B*‖z‖ ≤ ‖(quad c)^[i+1] z‖

public lemma center_upper (h : DeepLanding c n r B)
    (l : i < n) (w : x ∈ closedBall c r) : ‖(quad c)^[i] x‖ ≤ 2*‖critical i c‖ := by
  have a := (iterate_entire c i).mono (subset_univ (ball c (64*r)))
  have j : (64*r)*‖deriv ((quad c)^[i]) c‖/4 ≤ ‖critical i c‖ := by
    by_contra! e
    rw [critical_eq,← dist_zero_left] at e
    obtain ⟨y,u,k⟩ := koebe_quarter' a (h.injective l.le) (mem_ball.mpr e)
    have t := (h.injective le_rfl).deriv_ne_zero isOpen_ball u
      (iterate_entire c n _ (mem_univ _))
    rw [(state _ _ _).2.deriv,Rigidity.precritical_zero l k] at t
    exact t rfl
  rw [(state _ _ _).2.deriv] at j
  have f := (h.move l.le w).1
  rw [dist_eq_norm] at f
  change 64*r*‖dyn c i‖/4 ≤ _ at j
  linarith only [j,f,norm_nonneg (critical i c),
    norm_sub_norm_le ((quad c)^[i] x) (critical i c)]

namespace Good
variable (h : Good c z n C)
include h

public lemma chart (p : 0 < ‖z‖) (d : 0 < C) :
    ∃ r, DeepLanding c n r (8*C*‖z‖) ∧ 8*‖z‖^2 ≤ r := by
  have a : 0 < ‖dyn c n‖ := norm_pos_iff.mpr (dyn_before_return (a:=c) (n:=n) (fun i l g ↦ by
    have t := h.earlier i l
    rw [g,norm_zero] at t
    exact (show 0 < 8000*C*‖z‖ by positivity).not_ge t))
  refine ⟨8*C*‖z‖/‖dyn c n‖,
    ⟨by positivity,by positivity,div_mul_cancel₀ _ a.ne',?_,?_⟩,?_⟩
  · linarith only [h.last,mul_pos d p]
  · intro i l
    linarith only [h.earlier i l]
  rw [le_div_iff₀ a]
  linarith only [mul_le_mul_of_nonneg_right h.derivative p.le]

public lemma spread (p : 0 < ‖z‖) (d : 0 < C) : Spaced c z n (4000*C) := by
  obtain ⟨r,H,q⟩ := h.chart p d
  intro i l
  have w : quad c z ∈ closedBall c r := by
    rw [mem_closedBall,dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
    linarith only [q,sq_nonneg ‖z‖]
  rw [iterate_succ_apply]
  linarith only [H.prior l w]

end Good

end Branch

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
