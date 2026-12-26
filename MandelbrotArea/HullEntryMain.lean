module

public import MandelbrotArea.HullEntryBall
public import MandelbrotArea.HullEntryFloor
public import MandelbrotArea.HullEntryMiddle
public import MandelbrotArea.HullEntryPatch
public import MandelbrotArea.HullEntryShort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Entry of a middle vertical between two connected feet
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S : Layout Idx} {E : Passage S}
  {J : Set ℝ} {a b r s t u v : ℝ} {U K B W D Y : Set ℂ} {x y z : ℂ}
  {F G P : ℂ → ℂ} {n : ℕ}

/-- A positive central prefix enters, and stays in, the region
enclosed by a connector and its bottom arc. The side assumption
only concerns the physical image of nearby newly enclosed points. -/
public theorem Recovered.enter_trace (h : Recovered x n P (E.physical J) G F)
    (q : Projection U P) (o : IsOpen U)
    (j : IsOpen J) (m : J ⊆ E.baseInterval) (e : s ∈ J)
    (l : Icc a b ⊆ E.baseInterval) (w : s ∈ Ioo a b)
    (k : IsCompact D) (c : IsPreconnected D)
    (f : E.foot G a ∈ D) (g : E.foot G b ∈ D) (d : E.foot G s ∉ D)
    (v : ∀ᶠ z in 𝓝 (E.foot G s), z ∈ addedRegion (E.joinTrace G D a b) →
      z ∈ F ⁻¹' S.region)
    (p : t ∈ Ioc (0:ℝ) 1)
    (y : Disjoint (E.rise G s '' Ioc 0 t) (E.joinTrace G D a b)) :
    E.rise G s '' Ioc 0 t ⊆ addedRegion (E.joinTrace G D a b) := by
  have i := m e
  have b₀ := h.foot_cont.mono l
  have t₀ : IsCompact (E.joinTrace G D a b) :=
    k.union (isCompact_Icc.image_of_continuousOn b₀)
  obtain ⟨W,u,a₀⟩ := h.sheet.local_inj q o (h.foot_into i)
  have s₀ := inter_mem u (k.isClosed.isOpen_compl.mem_nhds d)
  obtain ⟨r,r₀,r₁,r₂⟩ := h.foot_ball j m e s₀
  have v₀ := h.patch_near i (Passage.reached_foot i) u a₀ r₁
    (ball_mem_nhds _ r₀) (r₂.mono_right inter_subset_left)
  have v₁ := filled_near_arc k c f g b₀ (h.foot_inj.mono l) w d
  have v₂ := h.patch_away r₁ inter_subset_right l
  have v₃ : Disjoint ((G ∘ E.start.chart) '' (ball (xy (s,0)) r ∩ band 1))
      (E.joinTrace G D a b) := by
    refine disjoint_union_right.mpr ⟨disjoint_left.mpr ?_,v₂⟩
    rintro _ ⟨z,m₀,rfl⟩
    exact (r₂ m₀).2
  have v₄ := accumulated_patch t₀ v₁ v v₀ (h.patch_connected r₁) v₃
  exact patch_prefix t₀ v₄
    (isPreconnected_Ioc.image _ ((h.rise_cont i e).mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right p.2)))) y
    (E.rise_patch G s r₀ p.1)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
