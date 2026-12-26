module

public import MandelbrotArea.ReturnFrameBasic
import MandelbrotArea.ReturnFrameKernel
import MandelbrotArea.ReturnFrameImages
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.Basic

/-!
# Persistence of compact inclusions between return charts
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {K : Set ℂ} {r σ : ℝ} {g f : ℂ → ℂ}
  {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ}

/-- A compact set inside the limiting chart image eventually lies in
every approximating image on the same open subdisk. -/
public theorem compact_inside (a : DiskMap f (f '' disk))
    (c : TendstoLocallyUniformlyOn P f F disk)
    (p : ∀ᶠ i in F, AnalyticOnNhd ℂ (P i) disk)
    (hr : r ≤ 1) (k : IsCompact K) (s : K ⊆ f '' ball 0 r) :
    ∀ᶠ i in F, K ⊆ P i '' ball 0 r := by
  have sub : ball (0:ℂ) r ⊆ disk := ball_subset_ball hr
  refine k.induction_on (p := fun T ↦ ∀ᶠ i in F, T ⊆ P i '' ball 0 r)
    (Eventually.of_forall fun _ ↦ empty_subset _)
    (fun _ _ h e ↦ e.mono fun _ t ↦ h.trans t)
    (fun _ _ u v ↦ (u.and v).mono fun _ h ↦ union_subset h.1 h.2) ?_
  intro y hy
  obtain ⟨z,hz,rfl⟩ := s hy
  have nu : ¬ f =ᶠ[𝓝 z] fun _ ↦ f z := by
    intro e
    have h : ∀ᶠ w in 𝓝[≠] z, w ∈ disk ∧ f w = f z :=
      (((show IsOpen disk from isOpen_ball).eventually_mem (sub hz)).and e).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨w,⟨hw,eq⟩,ne⟩ := (h.and self_mem_nhdsWithin).exists
    exact ne (a.bij.injOn hw (sub hz) eq)
  obtain ⟨V,v,t⟩ := persistent_image isOpen_ball (a.analytic.mono sub) (c.mono sub)
    (p.mono fun _ h ↦ h.mono sub) hz nu
  exact ⟨V,nhdsWithin_le_nhds v,t⟩

/-- A closed subdisk moving in one chart stays inside an open subdisk
moving in a second chart whenever the limiting images satisfy that inclusion. -/
public theorem moving_inside (u : Ultrafilter ι) (a : DiskMap f (f '' disk))
    (c : TendstoLocallyUniformlyOn P f (u : Filter ι) disk)
    (p : ∀ᶠ i in (u : Filter ι), AnalyticOnNhd ℂ (P i) disk)
    (d : TendstoLocallyUniformlyOn Q g (u : Filter ι) disk) (t : ContinuousOn g disk)
    (hr : r ≤ 1) (hσ : σ < 1) (s : g '' closedBall 0 σ ⊆ f '' ball 0 r) :
    ∀ᶠ i in (u : Filter ι), Q i '' closedBall 0 σ ⊆ P i '' ball 0 r := by
  have k := (isCompact_closedBall (0:ℂ) σ).image_of_continuousOn
    (t.mono (closedBall_subset_ball hσ))
  have o := a.openImage _ isOpen_ball (ball_subset_ball hr)
  obtain ⟨δ,hδ,b⟩ := k.exists_cthickening_subset_open o s
  filter_upwards [compact_inside a c p hr k.cthickening b,
    subdisk_inside u hσ t d isOpen_thickening (self_subset_thickening hδ _)] with i h j
  exact j.trans ((thickening_subset_cthickening _ _).trans h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
