module

public import MandelbrotArea.BaseBufferCut
public import MandelbrotArea.BaseBufferCont
public import MandelbrotArea.BaseBufferOpen
public import MandelbrotArea.BaseBufferCover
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
# Outer length loss at two cuts
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {U V W J K T : Set ℝ} {a b x y s r t : ℝ} {h : ℕ}
  {Idx : Type} {A B : Layout Idx} {E : Passage A}
  {G P : ℂ → ℂ} {Y Z : Set ℂ}

/-- Two quantiles of outer length suffice. This applies also to
the nonmeasurable set cut out by a first arrival condition. -/
public theorem buffer_loss (p : V ⊆ Icc a b) :
    volume.real (V \ bufferedBase V) ≤ 20 := by
  have m : volume V ≠ ⊤ := measure_ne_top_of_subset p (by simp)
  rcases le_or_gt (volume.real V) 20 with l|l
  · exact (measureReal_mono sdiff_subset m).trans l
  have z : V ∩ Iic (a-1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro s e
    exact (sub_lt_self a one_pos).not_ge ((p e.1).1.trans e.2)
  have y : V ∩ Iic b = V := inter_eq_self_of_subset_left fun _ e => (p e).2
  have h₀ : Icc 0 (volume.real V) ⊆
      Set.range (fun v : ℝ => volume.real (V ∩ Iic v)) := by
    simpa only [z,y,measureReal_empty] using intermediate_value_univ (a-1) b (left_cont m)
  obtain ⟨u,q₀⟩ := h₀ (show (10:ℝ) ∈ Icc 0 (volume.real V) from ⟨by norm_num,by linarith⟩)
  obtain ⟨v,q₁⟩ := h₀ (show volume.real V - 10 ∈ Icc 0 (volume.real V) from
    ⟨by linarith,by linarith⟩)
  change volume.real (V ∩ Iic u) = 10 at q₀
  change volume.real (V ∩ Iic v) = volume.real V - 10 at q₁
  have q₂ : volume.real (V ∩ Ici v) = 10 := by linarith [cut_add m v]
  have sub : V \ bufferedBase V ⊆ (V ∩ Iic u) ∪ (V ∩ Ici v) := by
    intro s e
    rcases le_or_gt s u with f|f
    · exact .inl ⟨e.1,f⟩
    exact .inr ⟨e.1,le_of_not_gt fun g => e.2 ⟨u,v,f,g,q₀,q₂⟩⟩
  have u₀ : (V ∩ Iic u) ∪ (V ∩ Ici v) ⊆ V := union_subset inter_subset_left inter_subset_left
  refine (measureReal_mono sub (measure_ne_top_of_subset u₀ m)).trans ?_
  exact (measureReal_union_le _ _).trans (by rw [q₀,q₂]; norm_num)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
