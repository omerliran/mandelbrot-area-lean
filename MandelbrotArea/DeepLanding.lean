module

public import MandelbrotArea.PhysicalGrowth
public import MandelbrotArea.TrapChart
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
A small last return with a buffer at all earlier times

The inverse over a disk about the last return gives injectivity on
a substantially larger disk than the one used for trapping.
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

public structure DeepLanding (c : ℂ) (n : ℕ) (r B : ℝ) : Prop where
  radius : 0 < r
  width : 0 < B
  size : r * ‖dyn c n‖ = B
  near : ‖critical n c‖ ≤ B
  far : ∀ i < n, 1000*B ≤ ‖critical i c‖

namespace DeepLanding
variable (h : DeepLanding c n r B)
include h

public lemma injective (l : i ≤ n) : InjOn ((quad c)^[i]) (ball c (64*r)) := by
  have p : 0 < 256*B := mul_pos (by norm_num) h.width
  have d (j) (k : j < n) : 256*B ≤ dist (critical j c) (critical n c) := by
    rw [dist_eq_norm]
    linarith only [h.near,h.far j k,h.width,norm_sub_norm_le (critical j c) (critical n c)]
  obtain ⟨g,u,e⟩ := land p (critical_eq n c).symm d
  have a := u.slope Charts.center_mem
  rw [e] at a
  have m : 0 < ‖dyn c n‖ := pos_of_mul_pos_right (h.width.trans_eq h.size.symm) h.radius.le
  have v : ball c (64*r) ⊆ g '' disk := by
    apply subset_trans _ (koebe_quarter u.ana u.inj)
    rw [e]
    apply ball_subset_ball
    apply le_of_mul_le_mul_left _ m
    change ‖dyn c n‖ * ‖deriv g 0‖ = _ at a
    linarith only [a,h.size]
  intro z w y s b
  have k : (quad c)^[n] z = (quad c)^[n] y := by
    rw [← Nat.sub_add_cancel l,iterate_add_apply,b,iterate_add_apply]
  obtain ⟨x,w',rfl⟩ := v w
  obtain ⟨y,s',rfl⟩ := v s
  rw [u.solves x w',u.solves y s'] at k
  exact congrArg g (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne') (add_left_cancel k))

public lemma move (l : i ≤ n) (w : z ∈ closedBall c r) :
    dist ((quad c)^[i] z) (critical i c) ≤ 2*r*‖dyn c i‖ ∧
    ‖mulAt c z i‖ ≤ 2 * ‖dyn c i‖ := by
  have k := physical_growth (z:=z) ((iterate_entire c i).mono (subset_univ _))
    (h.injective l) (by linarith only [mem_closedBall.mp w,h.radius])
  rw [(state _ _ _).2.deriv,(state _ _ _).2.deriv,← critical_eq] at k
  exact ⟨k.1.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mem_closedBall.mp w]) (norm_nonneg _)),k.2⟩

public lemma prior (l : i < n) (w : z ∈ closedBall c r) : 500*B ≤ ‖(quad c)^[i] z‖ := by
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
  rw [dist_comm,dist_eq_norm] at f
  change 64*r*‖dyn c i‖/4 ≤ _ at j
  linarith only [j,f,h.far _ l,h.width,norm_sub_norm_le (critical i c) ((quad c)^[i] z)]

end DeepLanding

end
end MandelbrotArea.Periods.Renorm.Visits
