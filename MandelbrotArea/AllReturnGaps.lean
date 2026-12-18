module

public import MandelbrotArea.MidpointClear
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
# A period independent gap bound at every nonzero return

The isolated period doubling case contributes only a constant.
Otherwise the original two target bound applies.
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

public lemma lateCost_mono (a : 0 ≤ t) (b : t ≤ B) : lateCost t ≤ lateCost B := by
  have y := pow_le_pow_left₀ a b 2
  have d : bufferCost t ≤ bufferCost B := by
    unfold bufferCost
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith only [y]) _) (by norm_num)
  have v := bufferCost_one t
  exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [d]) (by norm_num))
    y (sq_nonneg _) (by linarith only [d,v])

@[expose] public def gapCost (t : ℝ) := max (lateCost (9/4)) (separationCost t)

public lemma gapCost_pos (t : ℝ) : 0 < gapCost t :=
  lt_of_lt_of_le (by unfold lateCost bufferCost; positivity) (le_max_left _ _)

public lemma gapCost_mono (a : 0 ≤ t) (b : t ≤ B) : gapCost t ≤ gapCost B :=
  max_le_max le_rfl (separationCost_mono a b)

public theorem FirstHit.all_gaps (h : FirstHit c n) (v : NoShort c n) (p : 0 < R)
    (s : Schottky.clear c R n) (l : j < n) :
    R * ‖centerDerivative c n‖ ≤ gapCost (‖critical j c‖ * ‖dyn c n‖) := by
  let T := 256*‖critical j c‖^2*‖dyn c n‖
  have d := norm_pos_iff.mpr h.regular
  have z := norm_pos_iff.mpr (h.earlier j l)
  have r := (div_le_iff₀ (by positivity : 0 < 4*‖dyn c n‖)).mp (h.clear _ l)
  have y : 4*‖critical j c‖ ≤ T := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_right r z.le,z]
  by_cases w : ∃ i < n, i ≠ j ∧ ‖critical i c‖ ≤ T
  · obtain ⟨i,m,b,a⟩ := h.choose_mark v l y w
    have f : critical (i+1) c ≠ critical (j+1) c := by
      intro e
      norm_num [e] at a
    apply le_max_of_le_right
    apply (h.two_marks p s l m f).trans
    have t := dist_triangle (critical (j+1) c) c (critical (i+1) c)
    rw [dist_comm _ c,return_offset,return_offset] at t
    have g := price_log z a
      (t.trans (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) b 2) _))
    exact mul_le_mul_of_nonneg_left (add_le_add_left g _) (by positivity)
  have q : 2*(j+1) = n+1 := Classical.byContradiction fun e ↦ w (h.second v l e)
  push Not at w
  have a := first_visit (v _ l) z (fun i ii ↦ by
    have k := w i (ii.trans l) ii.ne
    linarith only [k,y,z])
  apply le_max_of_le_left
  exact (h.late_gap v p s l q.ge a).trans (lateCost_mono (by positivity) (h.mid_bound l q w))

public theorem center_gap (H : ↑components) (p : 0 < R)
    (s : Schottky.clear (central H).val R (period H-1)) (l : j < period H-1) :
    R * jac H ≤ gapCost (‖critical j (central H)‖ * ‖dyn (central H) (period H-1)‖) :=
  (central_hit H).all_gaps (before H (Dirichlet.center_in H)) p s l

end
end MandelbrotArea.Periods.Renorm.Visits
