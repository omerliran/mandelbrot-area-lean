module

public import MandelbrotArea.DiskLiftBasic

/-!
# Continuous lifts are holomorphic through open sheets
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {x : ℂ} {P g : ℂ → ℂ}

/-- A section through the specified point gives an open set where it is
a left inverse to the projection. -/
private theorem open_patch (p : Projection U P) (o : IsOpen U) (v : x ∈ disk) :
    ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ InjOn P W := by
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp o (P x) (p.into v)
  have m : P x ∈ ball (P x) r := mem_ball_self pos
  have := (convex_ball (P x) r).contractibleSpace ⟨_,m⟩
  obtain ⟨h,b,k⟩ := p.sections isOpen_ball (by unfold IsSimplyConnected; infer_instance) sub v m
  have l : LeftInvOn h P (h '' ball (P x) r) := fun _ e => b.left_on e
  exact ⟨_,b.open_sheet isOpen_ball,⟨_,m,k⟩,l.injOn⟩

public theorem Projection.through (p : Projection U P) (o : IsOpen U)
    (v : g x ∈ disk) (c : ContinuousAt g x) (d : AnalyticAt ℂ (P ∘ g) x) :
    AnalyticAt ℂ g x := by
  obtain ⟨W,u,i,k⟩ := open_patch p o v
  exact Extremal.through u i k (p.analytic _ v) c d

public theorem Projection.local_inj (p : Projection U P) (o : IsOpen U) (v : x ∈ disk) :
    ∃ W ∈ 𝓝 x, InjOn P W := by
  obtain ⟨W,u,i,k⟩ := open_patch p o v
  exact ⟨W,u.mem_nhds i,k⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
