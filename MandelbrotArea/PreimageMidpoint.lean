module

public import MandelbrotArea.PreimageChoice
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
One small cluster at the scale of a return forces a halfway visit and bounds the scaled return.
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
namespace Preimages
variable {h F : ℂ → ℂ} {d M T : ℝ}

namespace Visit
variable (s : Visit a n i r)
include s

public lemma close_image {ρ : ℝ} (l : DeepLanding a i ρ (16*‖critical i a‖))
    (v : y ∈ ball a ρ) (b : (quad a)^[i] y = 0)
    (d : r ≤ ρ) (h : 1024 * dist (critical (i+1) a) y ≤ r) :
    16*‖critical (i+1+i) a‖ ≤ ‖critical i a‖ := by
  have k := mem_ball.mp v
  have w : ball y ρ ⊆ ball a (64*ρ) :=
    ball_subset_ball' (by linarith only [k,l.radius])
  have q := physical_growth (z:=critical (i+1) a) ((iterate_entire _ _).mono (subset_univ _))
    ((l.injective le_rfl).mono w) (by linarith only [h,d,s.positive])
  have p := q.1
  rw [b,dist_zero_right,stage,(state _ _ _).2.deriv] at p
  have j := (l.move le_rfl (ball_subset_closedBall v)).2
  change ‖critical (i+1+i) a‖ ≤ 2 * _ * ‖mulAt a y i‖ at p
  linarith only [p,mul_le_mul_of_nonneg_left j (dist_nonneg (x:=critical (i+1) a) (y:=y)),
    mul_le_mul_of_nonneg_right (h.trans d) s.regular.le,l.size]

public lemma inside {ρ : ℝ} (v : r ≤ ρ) : critical (i+1) a ∈ ball a (64*ρ) := by
  rw [mem_ball,dist_comm,return_offset]
  linarith only [s.positive,s.close,v]

public lemma midpoint : i+1+i = n := by
  obtain ⟨ρ,y,l,v,b,d,_,h⟩ := s.pullback
  rcases lt_trichotomy (i+1+i) n with w|w|w
  · have k := s.close_image l v b d h
    have q := pow_le_pow_left₀ (by positivity) k 2
    linarith only [s.toNearest.lower w,s.close,s.positive,q]
  · exact w
  have p : (quad a)^[n-(i+1)] (critical (i+1) a) = 0 := by
    rw [stage,Nat.add_sub_of_le s.index,s.first.hit]
  have h₀ := s.index
  have t := (l.injective le_rfl).deriv_ne_zero isOpen_ball (s.inside d)
    (iterate_entire a i _ (mem_univ _))
  rw [(state _ _ _).2.deriv,Rigidity.precritical_zero (by omega : n-(i+1) < i) p] at t
  exact (t rfl).elim

public theorem bound : ‖critical i a‖ * ‖dyn a n‖ ≤ 4096 := by
  obtain ⟨ρ,y,l,_,_,d,_,_⟩ := s.pullback
  have g : ‖critical i a‖ * ‖dyn a i‖ ≤ 32 := by
    apply le_of_mul_le_mul_left _ s.value
    linarith only [l.size,mul_le_mul_of_nonneg_right (s.close.trans
      (mul_le_mul_of_nonneg_left d zero_le_two)) s.regular.le]
  have t := (physical_growth (z:=critical (i+1) a)
    ((iterate_entire a i).mono (subset_univ _)) (l.injective le_rfl) (by
      rw [dist_comm,return_offset]; linarith only [s.close,s.positive,d])).2
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv] at t
  change ‖mulAt a (critical (i+1) a) i‖ ≤ 2*‖dyn a i‖ at t
  have k := NeutralCycle.weight_add a a i (i+1)
  change dyn a (i+(i+1)) = mulAt a ((quad a)^[i+1] a) i * dyn a (i+1) at k
  rw [add_comm i,s.midpoint,← critical_eq,dyn_succ] at k
  rw [k,norm_mul,norm_mul,norm_mul,Complex.norm_two]
  linarith only [pow_le_pow_left₀ (by positivity) g 2,
    mul_le_mul_of_nonneg_left t (show 0 ≤ ‖critical i a‖^2*‖dyn a i‖ by positivity)]
end Visit

end Preimages

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
