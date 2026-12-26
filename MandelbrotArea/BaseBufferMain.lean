module

public import MandelbrotArea.BaseBufferLoss
public import MandelbrotArea.BaseBufferQuantiles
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
# Simultaneous trimming for all short first visits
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

/-- Keep all necessary first visits simultaneously, allowing buffers
on different bases for different targets. The total loss is linear in
the number of possible targets on this lane. -/
public theorem Passage.buffer_targets (E : Passage A) (B : Layout Idx)
    (P G : ℂ → ℂ) (h : ℕ) {L : Set (Set ℂ)} {N : ℕ}
    (k : L.Finite) (b₀ : L.ncard ≤ N) (j : J ⊆ E.baseInterval) (v : V ⊆ J) :
    ∃ W ⊆ V, volume.real V ≤ volume.real W + 20*(N:ℝ) ∧
      ∀ s ∈ W, ∀ Y ∈ L, ∀ t, EarlyHit E B P G J h Y s t →
        s ∈ bufferedBase (E.earlyBase B P G J h Y) := by
  let C := fun Y => E.earlyBase B P G J h Y
  let D := fun Y => C Y \ bufferedBase (C Y)
  have sub : ∀ Y, C Y ⊆ J := fun _ => Passage.earlyBase_sub
  have m : volume J ≠ ⊤ := measure_ne_top_of_subset j (by simp [Passage.baseInterval])
  have c : ∀ Y ∈ L, volume.real (D Y) ≤ 20 := fun Y _ => buffer_loss ((sub Y).trans j)
  refine ⟨_,sdiff_subset,outer_losses m k b₀
    (fun Y _ => sdiff_subset.trans (sub Y)) c v,?_⟩
  intro s g Y a₀ t r₀
  by_contra ne
  exact g.2 (mem_iUnion₂.mpr ⟨Y,a₀,⟨t,r₀⟩,ne⟩)

/-- At each retained first visit there are two separated sets of
possible flanks inside one small open base. -/
public theorem buffered_sides (o : IsOpen J) (m : volume J ≠ ⊤)
    (v : V ⊆ J) (p : s ∈ bufferedBase V) :
    ∃ U ⊆ V, ∃ W ⊆ V, U ⊆ Iio s ∧ W ⊆ Ioi s ∧
      volume.real U = 10 ∧ volume.real W = 10 ∧
      ∃ K ⊆ J, IsOpen K ∧ U ⊆ K ∧ W ⊆ K ∧ volume.real K ≤ 24 := by
  obtain ⟨U,a₀,W,b₀,c,d,e,f⟩ := bufferedBase_extract p
  exact ⟨U,a₀,W,b₀,c,d,e,f,buffers_cover o m (a₀.trans v) (b₀.trans v) e f⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
