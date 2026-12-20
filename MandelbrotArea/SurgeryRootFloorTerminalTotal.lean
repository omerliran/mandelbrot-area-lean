module

public import MandelbrotArea.SurgeryRootFloorSumBands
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The combined derivative size on a terminal block
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- Counting after the quadratic step gives a bound for the
derivatives before the step. -/
public theorem terminal_total :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {r : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → ‖critical n c‖ ≤ 3*r →
      (∀ i < t, 4*r ≤ ‖critical i c‖) →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ r ∧
        r ≤ ‖critical i c‖ ∧ ‖critical i c‖ ≤ 3*r) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨N,v⟩ := VariableDisk.block
  refine ⟨8+16*N,le_add_of_nonneg_right (by positivity),?_⟩
  intro c n t r I s p a b q
  have X := no_short_of_out s n
  have G (i) (h : i ∈ I) : ‖dyn c i‖ ≤ 8 * ‖dyn c n‖ := by
    obtain ⟨e,g,u,_⟩ := q i h
    rcases e.eq_or_lt with z|z
    · subst i
      linarith only [norm_nonneg (dyn c n)]
    have f (j) (y : j < n-i) : r ≤ dist (critical j c) (critical n c) := by
      rw [dist_eq_norm]
      linarith only [a,b _ (y.trans_le g),norm_le_norm_sub_add (critical j c) (critical n c)]
    have k := segment_bound X z p f (show (0:ℝ) < 1 by norm_num) le_rfl
    apply le_of_mul_le_mul_left _ p
    linarith only [k,mul_le_mul_of_nonneg_right u (norm_nonneg (dyn c n))]
  have W := sum_from_bands (fun i ↦ ‖dyn c i‖) N
    (fun i e ↦ Backward.regular X _ (q _ e).1) ?_ (by positivity) G
  · linarith only [W,norm_nonneg (dyn c n)]
  intro J D h d H
  apply v (m:=t+1) (D:=2*r*D) p (by positivity) (fun i e ↦ b i (by omega))
  · intro i e
    obtain ⟨_,_,_,l,g⟩ := q _ (h e)
    obtain ⟨w,k⟩ := H i e
    refine ⟨l,g,?_⟩
    rw [critical_step]
    constructor
    · exact mul_le_mul (by linarith only [l]) w d.le (by positivity)
    have y := mul_le_mul (show 2*‖critical i c‖ ≤ 6*r by linarith only [g])
      k (norm_nonneg _) (by positivity)
    linarith only [y,mul_pos p d]
  intro i e j g
  have l := (q _ (h e)).2.1
  have m := (q _ (h g)).1
  omega

end
end MandelbrotArea.Periods.Surgery.RootFloor
