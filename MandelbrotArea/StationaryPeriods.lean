module

public import MandelbrotArea.StationaryTypes
public import MandelbrotArea.StationaryStrip
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination

/-!
# The translation case has exactly the integral marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section
namespace Focus

/-- A nonconstant entire function of period one has no nonreal period. -/
public theorem real_period {v : ℂ → ℂ} {a : ℂ} (an : Differentiable ℂ v)
    (sl : deriv v 0 = 1) (per : Periodic v 1) (pa : Periodic v a) : a.im = 0 := by
  by_contra ne
  obtain ⟨C,c⟩ := (isCompact_closedBall (0:ℂ) (1+|a.im|)).exists_bound_of_continuousOn
    an.continuous.continuousOn
  have b : Bornology.IsBounded (range v) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C,?_⟩
    rintro _ ⟨z,rfl⟩
    let t := z.im / a.im
    let w := z - (⌊t⌋:ℂ) * a
    have iw : |w.im| ≤ |a.im| := by
      have e : w.im = (t-⌊t⌋)*a.im := by
        simp only [w,Complex.sub_im,Complex.mul_im,Complex.intCast_re,Complex.intCast_im,
          zero_mul,add_zero,sub_mul,t,div_mul_cancel₀ _ ne]
      rw [e,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le t))]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [Int.lt_floor_add_one t])
    rw [← pa.sub_int_mul_eq ⌊t⌋]
    change ‖v w‖ ≤ C
    rw [← per.sub_int_mul_eq ⌊w.re⌋,mul_one]
    apply c
    rw [mem_closedBall_zero_iff]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,Complex.intCast_re,Complex.sub_im,Complex.intCast_im,sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [iw,Int.lt_floor_add_one w.re]
  obtain ⟨m,eq⟩ := an.exists_const_forall_eq_of_bounded b
  have h : v = fun _ ↦ m := funext eq
  rw [h,deriv_const'] at sl
  simp at sl

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {v : ℂ → ℂ}

/-- Under equivariance, the translation case has exactly the integral
marks. It is enough to know the slope of the limit at the origin. -/
public theorem Translations.classify (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (tr : Translations A U) (an : Differentiable ℂ v) (sl : deriv v 0 = 1)
    (eq : ∀ {k : ι → ℕ} {a b : ℂ}, Track A (U : Filter ι) k a b →
      ∀ x : ℂ, v (a+b*x) = b*v x) :
    E A U = range (fun m : ℤ ↦ (m:ℂ)) ∧ Periodic v 1 := by
  have p {a : ℂ} (m : a ∈ E A U) : Periodic v a := by
    obtain ⟨k,b,t⟩ := orbit mu m
    intro x
    simpa only [tr t,one_mul,add_comm a] using eq t x
  have one := p (one_mem_E A U)
  refine ⟨Set.ext fun a ↦ ⟨fun m ↦ ?_,?_⟩,one⟩
  · obtain ⟨j,s⟩ := tr.real mu m (real_period an sl one (p m))
    exact ⟨j,s.symm⟩
  · rintro ⟨j,rfl⟩
    exact tr.int mu j

end Focus

end
end MandelbrotArea.Periods.Stationary
