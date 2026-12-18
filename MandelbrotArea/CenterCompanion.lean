module

public import MandelbrotArea.CenterFirstVisit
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
# A second marked point controlled in both directions

Write M for the derivative of the last univalent segment. A second
orbit mark can be chosen at distance at least 1/(1024 M²) from the
first mark. No lower bound on the original return gaps is assumed.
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

public lemma FirstHit.previous_size (h : FirstHit c n) (l : j < n) :
    1 ≤ 16 * ‖dyn c n‖^2 * ‖critical j c‖^2 := by
  have d := norm_pos_iff.mpr h.regular
  have y := (div_le_iff₀ (by positivity : 0 < 4 * ‖dyn c n‖)).mp (h.clear j l)
  have q := pow_le_pow_left₀ zero_le_one y 2
  linarith only [q]

public lemma FirstHit.far_mark (h : FirstHit c n) (l : j < n)
    (y : 2*‖critical j c‖ ≤ ‖critical i c‖) :
    1 ≤ 1024 * ‖dyn c n‖^2 * dist (critical (j+1) c) (critical (i+1) c) := by
  have w := dist_triangle c (critical (j+1) c) (critical (i+1) c)
  rw [return_offset,return_offset] at w
  have a : 3*‖critical j c‖^2 ≤ dist (critical (j+1) c) (critical (i+1) c) := by
    linarith only [w,pow_le_pow_left₀ (by positivity) y 2]
  linarith only [h.previous_size l,mul_le_mul_of_nonneg_left a (sq_nonneg ‖dyn c n‖)]

public lemma FirstHit.choose_mark (h : FirstHit c n) (s : NoShort c n)
    (l : j < n) (b : 4*‖critical j c‖ ≤ B) (w : ∃ i < n, i ≠ j ∧ ‖critical i c‖ ≤ B) :
    ∃ i < n, ‖critical i c‖ ≤ B ∧
      1 ≤ 1024 * ‖dyn c n‖^2 * dist (critical (j+1) c) (critical (i+1) c) := by
  let T := fun i ↦ i < n ∧ ‖critical i c‖ ≤ B
  have e : T j := ⟨l,by linarith [norm_nonneg (critical j c)]⟩
  have v : ∃ i, T i := ⟨_,e⟩
  let k := Nat.find v
  have m : T k := Nat.find_spec v
  have d : k ≤ j := Nat.find_min' v e
  by_cases r : 2*‖critical j c‖ ≤ ‖critical k c‖
  · exact ⟨k,m.1,m.2,h.far_mark l r⟩
  have t (i) (a : i < k) : 2*‖critical k c‖ ≤ ‖critical i c‖ := by
    have z : B < ‖critical i c‖ := lt_of_not_ge fun x ↦ Nat.find_min v a ⟨by omega,x⟩
    linarith only [r,z,b]
  rcases d.eq_or_lt with y|y
  · obtain ⟨i,u,o,f⟩ := w
    have q : k < i := lt_of_le_of_ne (Nat.find_min' v ⟨u,f⟩) (by omega)
    refine ⟨i,u,f,?_⟩
    rw [← y]
    exact h.first_distance s q u t
  refine ⟨k,m.1,m.2,?_⟩
  rw [dist_comm]
  exact h.first_distance s y l t

public theorem FirstHit.companion (h : FirstHit c n) (s : NoShort c n) (l : j < n)
    (q : 2*(j+1) ≠ n+1) :
    ∃ i < n, ‖critical i c‖ ≤ 256 * ‖critical j c‖^2 * ‖dyn c n‖ ∧
      1 ≤ 1024 * ‖dyn c n‖^2 * dist (critical (j+1) c) (critical (i+1) c) := by
  apply h.choose_mark s l _ (h.second s l q)
  have d := norm_pos_iff.mpr h.regular
  have t := (div_le_iff₀ (by positivity : 0 < 4*‖dyn c n‖)).mp (h.clear _ l)
  linarith only [mul_le_mul_of_nonneg_right t (norm_nonneg (critical j c)),
    norm_nonneg (critical j c)]

end
end MandelbrotArea.Periods.Renorm.Visits
