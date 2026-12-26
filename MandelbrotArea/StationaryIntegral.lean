module

public import MandelbrotArea.StationaryExcess
public import MandelbrotArea.StationaryOverlap
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Ray.Misc.Complex

/-!
# Integrating a nonnegative density over overlapping analytic images

Change variables on each node, then count the image indicators pointwise.
-/

open Set MeasureTheory
open scoped Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

private lemma node_integral {K : Set ℂ} {L : ℂ → ℝ} {f : ℂ → ℂ}
    (k : IsCompact K) (i : Integrable L) (a : AnalyticOnNhd ℂ f K)
    (u : Set.InjOn f K) :
    IntegrableOn (fun z ↦ ‖deriv f z‖^2 * L (f z)) K ∧
      (∫ z in K, ‖deriv f z‖^2 * L (f z)) = ∫ y in f '' K, L y := by
  have d : ∀ z ∈ K, HasFDerivWithinAt f (fderiv ℝ f z) K z :=
    fun z h ↦ ((a z h).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
  have e : Set.EqOn (fun z ↦ |(fderiv ℝ f z).det| • L (f z))
      (fun z ↦ ‖deriv f z‖^2 * L (f z)) K := by
    intro z hz
    simp only [Complex.fderiv_det (a z hz).differentiableAt, abs_sq, smul_eq_mul]
  have v : IntegrableOn L (f '' K) := i.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume k.measurableSet d u] at v
  refine ⟨v.congr_fun e k.measurableSet, ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume k.measurableSet d u]
  exact setIntegral_congr_fun k.measurableSet e.symm

/-- A pointwise overlap bound on the images bounds the integral of the
sum of the pulled back densities by the same multiple of the total mass. -/
public theorem overlap_integral {K : Set ℂ} {L : ℂ → ℝ} {m N : ℕ} {x : ℕ → ℂ → ℂ}
    (k : IsCompact K) (i : Integrable L) (p : ∀ z, 0 ≤ L z)
    (a : ∀ j < m, AnalyticOnNhd ℂ (x j) K)
    (u : ∀ j < m, Set.InjOn (x j) K)
    (ov : ∀ y, ((Finset.range m).filter fun j ↦ y ∈ x j '' K).card ≤ N) :
    let E := fun z ↦ ∑ j ∈ Finset.range m, ‖deriv (x j) z‖^2 * L (x j z)
    IntegrableOn E K ∧ (∫ z in K, E z) ≤ (N:ℝ) * ∫ z, L z := by
  let F (j : ℕ) (z : ℂ) := ‖deriv (x j) z‖^2 * L (x j z)
  let G (j : ℕ) := (x j '' K).indicator L
  have meas (j) (h : j ∈ Finset.range m) : MeasurableSet (x j '' K) :=
    (k.image_of_continuousOn (a j (Finset.mem_range.mp h)).continuousOn).measurableSet
  have fr (j) (h : j ∈ Finset.range m) :
      IntegrableOn (F j) K ∧ (∫ z in K, F j z) = ∫ y, G j y := by
    rw [show (∫ y, G j y) = ∫ y in x j '' K, L y from integral_indicator (meas j h)]
    exact node_integral k i (a j (Finset.mem_range.mp h)) (u j (Finset.mem_range.mp h))
  have fi : ∀ j ∈ Finset.range m, Integrable (F j) (volume.restrict K) :=
    fun j h ↦ (fr j h).1
  have gi : ∀ j ∈ Finset.range m, Integrable (G j) :=
    fun j h ↦ i.indicator (meas j h)
  refine ⟨integrable_finsetSum _ fi, ?_⟩
  calc
    _ = ∑ j ∈ Finset.range m, ∫ z in K, F j z := integral_finsetSum _ fi
    _ = ∑ j ∈ Finset.range m, ∫ y, G j y := Finset.sum_congr rfl (fun j h ↦ (fr j h).2)
    _ = ∫ y, ∑ j ∈ Finset.range m, G j y := (integral_finsetSum _ gi).symm
    _ ≤ ∫ y, (N:ℝ) * L y := by
      apply integral_mono (integrable_finsetSum _ gi) (i.const_mul (N:ℝ))
      intro y
      simp only [G, Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ov y)) (p y)
    _ = _ := integral_const_mul _ _

end
end MandelbrotArea.Periods.Stationary
