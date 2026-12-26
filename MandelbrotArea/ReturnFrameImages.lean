module

public import MandelbrotArea.ReturnFrameBasic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Basic

/-!
# Limits of moving charts on closed subdisks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {V : Set ℂ} {x : ℂ} {r : ℝ} {f : ℂ → ℂ}
  {ι : Type*} {F : Filter ι} {P : ι → ℂ → ℂ} {X : ι → ℂ}

/-- Locally uniform convergence also controls evaluation at moving chart points. -/
public theorem chart_move (a : ContinuousOn f disk) (c : TendstoLocallyUniformlyOn P f F disk)
    (l : Tendsto X F (𝓝 x)) (h : x ∈ disk) : Tendsto (fun i => P i (X i)) F (𝓝 (f x)) := by
  apply c.tendsto_comp (a x h) h
  rwa [(show IsOpen disk from isOpen_ball).nhdsWithin_eq h]

/-- A limit of points on moving closed subdisks still has a preimage on that subdisk. -/
public theorem subdisk_limit (u : Ultrafilter ι) (hr : r < 1)
    (a : ContinuousOn f disk) (c : TendstoLocallyUniformlyOn P f (u : Filter ι) disk)
    (l : Tendsto X (u : Filter ι) (𝓝 x))
    (p : ∀ᶠ i in (u : Filter ι), X i ∈ P i '' closedBall 0 r) :
    x ∈ f '' closedBall 0 r := by
  let Y := fun i ↦ invFunOn (P i) (closedBall 0 r) (X i)
  have mem : closedBall (0 : ℂ) r ∈ u.map Y :=
    Ultrafilter.mem_map.mpr (p.mono fun _ h ↦ invFunOn_mem h)
  obtain ⟨y, hy, lim⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ mem
  rw [Ultrafilter.coe_map] at lim
  have t : Tendsto Y (u : Filter ι) (𝓝 y) := lim
  have e : (fun i ↦ P i (Y i)) =ᶠ[(u : Filter ι)] X := p.mono fun _ h ↦ invFunOn_eq h
  exact ⟨y, hy, tendsto_nhds_unique
    ((chart_move a c t (closedBall_subset_ball hr hy)).congr' e) l⟩

/-- An open set containing the limiting closed subdisk image eventually contains
all the corresponding moving images. -/
public theorem subdisk_inside (u : Ultrafilter ι) (hr : r < 1)
    (a : ContinuousOn f disk) (c : TendstoLocallyUniformlyOn P f (u : Filter ι) disk)
    (o : IsOpen V) (p : f '' closedBall 0 r ⊆ V) :
    ∀ᶠ i in (u : Filter ι), P i '' closedBall 0 r ⊆ V := by
  have sub : closedBall (0 : ℂ) r ⊆ disk := closedBall_subset_ball hr
  have k := isCompact_closedBall (0 : ℂ) r
  obtain ⟨δ, pos, inc⟩ := (k.image_of_continuousOn (a.mono sub)).exists_thickening_subset_open o p
  have t := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (show IsOpen disk from isOpen_ball)).mp c _ sub k
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp t δ pos] with i hi
  rintro _ ⟨w, hw, rfl⟩
  exact inc (mem_thickening_iff.mpr ⟨f w, mem_image_of_mem f hw,
    (dist_comm _ _).trans_lt (hi w hw)⟩)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
