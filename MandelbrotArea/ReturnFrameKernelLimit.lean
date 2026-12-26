module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameKernel
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Limit of univalent disk maps

An identification of two points by a nonconstant limit would persist
on disjoint neighborhoods and violate injectivity of the approximants.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {f : ℂ → ℂ} {ι : Type*} {F : Filter ι} {P : ι → ℂ → ℂ}

/-- Local uniform limits of univalent disk charts remain disk charts
whenever the derivative at the origin stays nonzero in the limit. -/
public theorem limit_disk [F.NeBot] (a : AnalyticOnNhd ℂ f disk)
    (l : TendstoLocallyUniformlyOn P f F disk)
    (p : ∀ᶠ i in F, DiskMap (P i) (P i '' disk)) (h : deriv f 0 ≠ 0) :
    DiskMap f (f '' disk) := by
  have pre : IsPreconnected disk := (convex_ball _ _).isPreconnected
  have o : IsOpen disk := isOpen_ball
  have nc : ¬ ∃ w, ∀ z ∈ disk, f z = w := by
    rintro ⟨w,k⟩
    have e : f =ᶠ[𝓝 0] fun _ ↦ w :=
      eventually_of_mem (o.mem_nhds (mem_ball_self one_pos)) k
    exact h (e.deriv_eq.trans (deriv_const _ _))
  have op := (a.is_constant_or_isOpen pre).resolve_left nc
  have keep (x : ℂ) (hx : x ∈ disk) (U : Set ℂ) (ou : IsOpen U) (m : x ∈ U) :
      ∀ᶠ i in F, f x ∈ P i '' (disk ∩ U) := by
    have nu : ¬ f =ᶠ[𝓝 x] fun _ ↦ f x := by
      intro e
      have eq := a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const pre hx e
      exact nc ⟨f x,fun _ hz ↦ eq hz⟩
    obtain ⟨V,hV,t⟩ := persistent_image (o.inter ou) (a.mono inter_subset_left)
      (l.mono inter_subset_left) (p.mono fun _ q ↦ q.analytic.mono inter_subset_left)
      ⟨hx,m⟩ nu
    exact t.mono fun _ s ↦ s (mem_of_mem_nhds hV)
  refine ⟨a,InjOn.bijOn_image ?_,fun A u s ↦ op A s u⟩
  intro x hx y hy eq
  by_contra ne
  obtain ⟨U,V,ou,ov,u,v,d⟩ := t2_separation ne
  obtain ⟨i,q,⟨b,hb,r⟩,⟨c,hc,s⟩⟩ :=
    (p.and ((keep x hx U ou u).and (keep y hy V ov v))).exists
  have bc := q.bij.injOn hb.1 hc.1 (r.trans (eq.trans s.symm))
  exact Set.disjoint_left.mp d (bc ▸ hb.2) hc.2

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
