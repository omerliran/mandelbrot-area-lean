module

public import MandelbrotArea.ReturnFrameStableIterate
public import MandelbrotArea.ReturnFrameKernel
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Disjointness of the limiting physical images

A common value in the limit would have a fixed neighborhood covered by
the first moving image. A single point in the second moving image would
then eventually enter that neighborhood.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

private lemma disjoint_limits [F.NeBot] (a : AnalyticOnNhd ℂ f disk)
    (c : TendstoLocallyUniformlyOn P f F disk) (d : TendstoLocallyUniformlyOn Q g F disk)
    (p : ∀ᶠ i in F, AnalyticOnNhd ℂ (P i) disk)
    (n : ∀ z ∈ disk, ¬ f =ᶠ[𝓝 z] fun _ ↦ f z)
    (h : ∀ᶠ i in F, Disjoint (P i '' disk) (Q i '' disk)) :
    Disjoint (f '' disk) (g '' disk) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
  obtain ⟨V,t,m⟩ := persistent_image isOpen_ball a c p hz (n z hz)
  have l := d.tendsto_at hw
  rw [e] at l
  obtain ⟨i,b,r,u⟩ := (h.and (m.and (l.eventually t))).exists
  exact disjoint_left.mp b (r u) (mem_image_of_mem _ hw)

/-- Disjoint levels of a physical tower remain disjoint in any limit
with nonzero scale and nondegenerate disk charts. -/
public theorem frame_disjoint [F.NeBot] (m i j : ℕ) (u : Tendsto X F (𝓝 x))
    (v : dyn x m ≠ 0) (s : DiskMap ψ (ψ '' disk)) (t : DiskMap φ (φ '' disk))
    (c : TendstoLocallyUniformlyOn P ψ F disk) (d : TendstoLocallyUniformlyOn Q φ F disk)
    (p : ∀ᶠ a in F, DiskMap (P a) (P a '' disk) ∧ DiskMap (Q a) (Q a '' disk) ∧
      Disjoint ((quad (X a))^[i] '' (physical m (X a) '' (P a '' disk)))
        ((quad (X a))^[j] '' (physical m (X a) '' (Q a '' disk)))) :
    Disjoint ((quad x)^[i] '' (physical m x '' (ψ '' disk)))
      ((quad x)^[j] '' (physical m x '' (φ '' disk))) := by
  simp only [← image_comp] at p ⊢
  exact disjoint_limits (frame_iterate_analytic m i x s.analytic)
    (frame_iterate_limit m i u v s.analytic c) (frame_iterate_limit m j u v t.analytic d)
    (p.mono fun a h ↦ frame_iterate_analytic m i (X a) h.1.analytic)
    (fun _ hz ↦ frame_iterate_nonconstant i v s hz) (p.mono fun _ h ↦ h.2.2)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
