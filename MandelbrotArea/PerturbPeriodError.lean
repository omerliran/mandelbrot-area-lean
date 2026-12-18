module

public import MandelbrotArea.PerturbArea
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform control of the unweighted error over all periods
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

public lemma abs_sum {ι : Type*} {f : ι → ℝ} {y : ℝ}
    (h : HasSum f y) : |y| ≤ ∑' i, |f i| := by
  rw [← h.tsum_eq,← Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h.summable.norm

namespace Atlas
variable (H : Atlas T)

public lemma term_bound (p : ‖e‖ < 1) :
    Summable (H.term e) ∧ ∑' i, H.term e i ≤ allowance := by
  have t : (fun U ↦ ∑' n, H.term e (U,n)) = H.area e := funext fun U ↦
    (H.area_sum p U).tsum_eq
  have m : 0 ≤ H.term e := by
    intro x
    simp only [Pi.zero_apply,term]
    positivity
  have b := H.area_bound p
  have u := (summable_prod_of_nonneg m).mpr
    ⟨fun U ↦ (H.area_sum p U).summable,t.symm ▸ b.1⟩
  exact ⟨u,by rw [u.tsum_prod,t];exact b.2⟩

public lemma energy : Energy (fun p : ↑components × ℕ ↦ π*p.2) H.coeff allowance := by
  refine ⟨fun i ↦ by positivity,fun i ↦ coefficients (H.label i.1).analytic i.2,?_⟩
  intro z l I
  obtain ⟨s,b⟩ := H.term_bound l
  exact (s.sum_le_tsum I (fun i _ ↦ by unfold term;positivity)).trans b

public lemma component_error (l : ‖e‖ < 1) :
    ∑' U, |H.area e U - H.area 0 U| ≤ 4*allowance*‖e‖ := by
  have m : ‖(0:ℂ)‖ < 1 := by norm_num
  have u := ((H.term_bound l).1.sub (H.term_bound m).1).abs
  have v : (∑' i, |H.term e i-H.term 0 i|) ≤ 4*allowance*‖e‖ := H.energy.variation l
  rw [u.tsum_prod] at v
  exact (Summable.tsum_le_tsum (fun U ↦ abs_sum ((H.area_sum l U).sub (H.area_sum m U)))
    ((H.area_bound l).1.sub (H.area_bound m).1).abs u.prod).trans v

include H in
public theorem period_error (l : ‖e‖ < 1) :
    Summable (fun k ↦ |volume.real (locus (T e) k)-Periods.area k|) ∧
    ∑' k, |volume.real (locus (T e) k)-Periods.area k| ≤ 4*allowance*‖e‖ := by
  have z : ‖(0:ℂ)‖ < 1 := by norm_num
  have a := ((H.area_bound l).1.sub (H.area_bound z).1).abs
  have m := a.hasSum.tsum_fiberwise period
  have w (k) : |volume.real (locus (T e) k)-Periods.area k| ≤
      ∑' U : ↑(period ⁻¹' {k}), |H.area e U.val-H.area 0 U.val| := by
    have t := H.layer_area z k
    rw [H.initial.locus_eq (H.deformation.small _ z.le)] at t
    exact abs_sum ((H.layer_area l k).sub t)
  have u := m.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) w
  exact ⟨u,(Summable.tsum_le_tsum w u m.summable).trans
    (m.tsum_eq.le.trans (H.component_error l))⟩

end Atlas

end
end MandelbrotArea.Periods.Perturbation
