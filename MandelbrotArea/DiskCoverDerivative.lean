module

public import MandelbrotArea.DiskCoverBasic

/-!
# Sections rule out critical points over the target
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {x : ℂ} {P : ℂ → ℂ}

/-- Differentiate the identity on a small ball along the section through `x`. -/
public theorem Sections.nonzero (q : Sections U P) (o : IsOpen U)
    (p : x ∈ disk) (d : AnalyticAt ℂ P x) (h : P x ∈ U) : deriv P x ≠ 0 := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o (P x) h
  have m : P x ∈ ball (P x) r := mem_ball_self pos
  have := (convex_ball (P x) r).contractibleSpace ⟨_,m⟩
  obtain ⟨g,b,k⟩ := q isOpen_ball (by unfold IsSimplyConnected; infer_instance) sub p m
  have a : HasDerivAt P (deriv P x) (g (P x)) := k.symm ▸ d.differentiableAt.hasDerivAt
  have c := a.comp (P x) (b.analytic _ m).differentiableAt.hasDerivAt
  have e := c.unique ((hasDerivAt_id (P x)).congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (P x) pos] with z hz using b.right z hz))
  intro zero
  rw [zero,zero_mul] at e
  exact zero_ne_one e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
