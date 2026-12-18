module

public import MandelbrotArea.PhaseInjection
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
# Injectivity on each part of a segment

A large segment may need many small neighborhoods, but a common
radius is available throughout the segment.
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

namespace Landing
variable (h : Landing c x n)
include h

public lemma compare (d : Balance c x n B z) (e : Balance c x n K y)
    (l : i < n) (v : (quad c)^[i] y ≠ 0) :
    ‖(quad c)^[i] z‖ ≤ B*K*‖(quad c)^[i] y‖ := by
  have a := d.upper _ l
  have b := e.lower _ l
  have r := one_pos.trans_le d.one
  rw [phase,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr (h.earlier l))] at a
  rw [phase,inv_div,norm_div,norm_neg,div_le_iff₀ (norm_pos_iff.mpr v)] at b
  exact a.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b r.le)

public lemma segment (p : 0 < R) (v : Guard c n R q y) (a : Balance c x n B y)
    (w : dist y z ≤ R/4) :
    InjOn ((quad c)^[n]) (ball z ((R/4)/(4*(localCost q B*localCost q B)))) := by
  have k := localCost_one a.one q
  have t (i) (l : i < n) : (quad c)^[i] z ≠ 0 := by
    intro e
    have b : z ∈ ball y R := mem_ball.mpr (by rw [dist_comm]; linarith)
    exact v.avoid _ l _ b e
  apply inject_of_moduli (by positivity) (one_le_mul_of_one_le_of_one_le k k) t
  exact fun i l u d ↦ h.compare
    (h.spread p v a (by linarith only [dist_triangle_right u y z,mem_ball.mp d,w]))
    (h.spread p v a (by rw [dist_comm]; linarith only [w,p])) l (t _ l)

end Landing

namespace Walk
variable {P : ℂ → Prop}

public theorem ratio (s : Walk P R x y m)
    (k : ∀ z, P z → ∀ w, P w → dist z w ≤ R → ‖f z‖ ≤ 2*‖f w‖) :
    ‖f x‖ ≤ 2^m*‖f y‖ := by
  induction s with
  | nil => simp
  | cons a e w ih =>
    apply (k _ a _ w.first e).trans
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (by norm_num)

end Walk

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
