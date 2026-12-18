module

public import MandelbrotArea.AllReturnGaps
public import MandelbrotArea.CubicVacancy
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
# Coverage by gaps and critical values at centers

All quantities in the sufficient condition are values of finite
orbits, distances, and gaps to strictly smaller periods.
No derivative in the parameter variable is required as input.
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

@[expose] public def returnSize (H : ↑components) (j : ℕ) :=
  ‖critical j (central H)‖ * ‖dyn (central H) (period H-1)‖

public lemma returnSize_nonneg (H : ↑components) (j : ℕ) :
    0 ≤ returnSize H j := mul_nonneg (norm_nonneg _) (norm_nonneg _)

public theorem gap_coverage (l : 0 < L) (w :
    ∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧ ∃ j < period H-1,
      returnSize H j ≤ B ∧ ∃ R, 0 < R ∧ dist c (central H).val ≤ L*R ∧
        Schottky.clear (central H).val R (period H-1)) : Ample c := by
  have d := gapCost_pos B
  apply infinite_scores (show 0 < (L * gapCost B)^2 by positivity)
  intro t
  have k := (t.eventually_all (p:=fun H n ↦ period H < n)).mpr
    (fun H _ ↦ eventually_gt_atTop (period H))
  obtain ⟨n,⟨H,y,j,i,e,R,p,s,h⟩,u⟩ := (w.and_eventually k).exists
  have b : dist c (central H).val * jac H ≤ L * gapCost B := by
    calc
      _ ≤ L*R * jac H := mul_le_mul_of_nonneg_right s (jac_pos H).le
      _ = L*(R*jac H) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((center_gap H p h i).trans (gapCost_mono (returnSize_nonneg H j) e)) l.le
  exact y.not_gt (u H (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos H).le) b 2))

public theorem gaps_finite (v : 0 < L) (w :
    ∀ᶠ n : ℕ in atTop, ∃ I : Finset ↑components, I.card = n ∧
      ∀ H ∈ I, ∃ j < period H-1, returnSize H j ≤ B ∧
        ∃ R, 0 < R ∧ dist c (central H).val ^ 2 ≤ L*n*R^2 ∧
          Schottky.clear (central H).val R (period H-1)) : Ample c := by
  have d := gapCost_pos B
  refine ⟨L * gapCost B ^ 2,by positivity,?_⟩
  filter_upwards [w] with n h
  obtain ⟨I,b,t⟩ := h
  refine ⟨I,b,fun H y ↦ ?_⟩
  obtain ⟨j,i,e,R,p,s,l⟩ := t H y
  have k := (center_gap H p l i).trans (gapCost_mono (returnSize_nonneg H j) e)
  have q := pow_le_pow_left₀ (mul_nonneg p.le (jac_pos H).le) k 2
  have g := (mul_le_mul_of_nonneg_left (center_estimate H).2
    (sq_nonneg (dist c (central H).val)))
  refine g.trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  linarith only [mul_le_mul_of_nonneg_right s (sq_nonneg (jac H)),
    mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ L*n)]

end
end MandelbrotArea.Periods.Renorm.Visits
