module

public import MandelbrotArea.ReturnFrameBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Restricting return charts to smaller concentric disks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {f : ℂ → ℂ} {t : ℝ}

@[expose] public def shrink (f : ℂ → ℂ) (t : ℝ) (z : ℂ) := f ((t:ℂ)*z)

public lemma shrink_image (f : ℂ → ℂ) (p : 0 < t) (r : ℝ) :
    shrink f t '' ball 0 r = f '' ball 0 (t*r) := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨(t:ℂ)*z, ?_, rfl⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) p
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨z / t, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg p.le,
        div_lt_iff₀ p, mul_comm r]
      exact mem_ball_zero_iff.mp hz
    · rw [shrink, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')]

public lemma shrink_disk (f : ℂ → ℂ) (p : 0 < t) :
    shrink f t '' disk = f '' ball 0 t := by
  rw [disk, shrink_image f p, mul_one]

public lemma shrink_mem (p : 0 < t) (q : t < 1) {z : ℂ} (hz : z ∈ disk) :
    (t:ℂ)*z ∈ disk := by
  rw [disk, mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.le]
  exact (mul_le_of_le_one_right p.le (mem_ball_zero_iff.mp hz).le).trans_lt q

public lemma shrink_chart (a : DiskMap f (f '' disk)) (p : 0 < t) (q : t < 1) :
    DiskMap (shrink f t) (shrink f t '' disk) := by
  refine DiskMap.of_bij ?_ (InjOn.bijOn_image ?_)
  · intro z hz
    exact (a.analytic _ (shrink_mem p q hz)).comp (analyticAt_const.mul analyticAt_id)
  intro z hz w hw e
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')
    (a.bij.injOn (shrink_mem p q hz) (shrink_mem p q hw) e)

public lemma shrink_norm (a : AnalyticOnNhd ℂ f disk) (p : 0 < t) :
    ‖deriv (shrink f t) 0‖ = t * ‖deriv f 0‖ := by
  have h := (hasDerivAt_id' (0:ℂ)).const_mul (t:ℂ)
  have k : AnalyticAt ℂ f ((t:ℂ)*0) := by simpa using a 0 Charts.center_mem
  change ‖deriv (f ∘ fun z ↦ (t:ℂ)*z) 0‖ = _
  rw [(k.differentiableAt.hasDerivAt.comp 0 h).deriv, mul_zero, mul_one, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg p.le, mul_comm]

public lemma shrink_closure (a : ContinuousOn f disk) (p : 0 < t) (q : t < 1) :
    closure (shrink f t '' disk) ⊆ f '' closedBall 0 t := by
  rw [shrink_disk f p]
  exact closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall _ _).image_of_continuousOn
      (a.mono (closedBall_subset_ball q))).isClosed

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
