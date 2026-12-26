module

public import MandelbrotArea.ShoreAxisBasic

/-!
# The disk and the upper half-plane in endpoint coordinates
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {L₀ R₀ z w : ℂ}

public theorem Ends.up (d : Ends L₀ R₀) (i : z ∈ disk) :
    0 < (target L₀ R₀ z).im := by
  rw [d.height]
  exact flatten_pos d.right i

public theorem Ends.in_disk (d : Ends L₀ R₀) (i : 0 < w.im) :
    source L₀ R₀ w ∈ disk := by
  apply bend_inside d.right
  rwa [Complex.add_im,d.zero_im,add_zero]

public theorem Ends.undo (d : Ends L₀ R₀) (i : z ≠ R₀) :
    source L₀ R₀ (target L₀ R₀ z) = z := by
  rw [source,target,sub_add_cancel,bend_flatten d.right i]

private lemma Ends.denominator (d : Ends L₀ R₀) (i : 0 ≤ w.im) :
    w + flatten R₀ L₀ + Complex.I ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  rw [Complex.add_im,Complex.add_im,d.zero_im,add_zero,Complex.I_im,Complex.zero_im] at h
  exact (add_pos_of_nonneg_of_pos i one_pos).ne' h

public theorem Ends.back (d : Ends L₀ R₀) (i : 0 ≤ w.im) :
    target L₀ R₀ (source L₀ R₀ w) = w := by
  rw [target,source,flatten_bend d.right (d.denominator i),add_sub_cancel_right]

public theorem Ends.source_reg (d : Ends L₀ R₀) (i : 0 ≤ w.im) :
    AnalyticAt ℂ (source L₀ R₀) w :=
  (bend_reg R₀ (d.denominator i)).comp (f := fun z => z + flatten R₀ L₀)
    (analyticAt_id.add analyticAt_const)

public theorem Ends.target_reg (d : Ends L₀ R₀) (i : z ≠ R₀) :
    AnalyticAt ℂ (target L₀ R₀) z :=
  (flatten_reg i).sub
    ((flatten_reg d.distinct).comp (f := fun _ : ℂ => L₀) analyticAt_const)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
