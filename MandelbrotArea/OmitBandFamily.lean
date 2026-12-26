module

public import MandelbrotArea.OmitBandBasic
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
# Choosing representatives of accessible sheets
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open scoped ENNReal
variable {Λ : Type} {Idx : Type} {S : Layout Idx} {E : Passage S} {X : Side S}
  {G H : ℂ → ℂ} {V W : ℂ → ℝ} {L : ℝ → ℂ}
  {A D : Set ℂ} {J K : Set ℝ} {a b s t k r : ℝ} {n : ℕ} {z : ℂ}
  {i : Idx} {R : Set (Lane S × Bool)} {F : Λ → ℂ → ℂ} {Q : ℂ → ℂ} {a₀ : ℂ}

/-- Only the restriction of a physical sheet to the disk matters. -/
public theorem StripTest.from_eq (t : StripTest G A V) (s : A ⊆ band 1)
    (p : EqOn G H (band 1)) (d : StripMap H) : StripTest H A V := by
  refine ⟨d.reg.mono s,fun z a => ?_⟩
  have m : G =ᶠ[𝓝 z] H := (band_open 1).eventually_mem (s a) |>.mono fun _ h => p h
  rw [← m.deriv_eq,← p (s a)]
  exact t.major z a

/-- Choose a representative of each restriction. The index set may be empty. -/
public theorem sheet_family (Q : ℂ → ℂ) (X : Side S) (r : ℝ) (a₀ : ℂ) :
    ∃ U : ↥(sheetSet Q X r a₀) → ℂ → ℂ, (∀ l, FromMark Q (U l) X r a₀) ∧
      ∀ G, FromMark Q G X r a₀ → ∃ l, EqOn (U l) G disk := by
  have h (l : ↥(sheetSet Q X r a₀)) :
      ∃ G, FromMark Q G X r a₀ ∧ (fun z : ↥disk => G z) = l.val := l.property
  choose U p e using h
  refine ⟨U,p,fun G m => ?_⟩
  let l : ↥(sheetSet Q X r a₀) := ⟨_,m.mem⟩
  exact ⟨l,fun z hz => congrFun (e l) ⟨z,hz⟩⟩

public theorem Layout.rest_le (S : Layout Idx) (i : Idx) (R : Set (Lane S × Bool)) :
    volume.real (S.rest i R) ≤ S.width i := by
  refine (measureReal_mono (show S.rest i R ⊆ S.frame i (S.seam i) from
    sdiff_subset) measure_Ico_lt_top.ne).trans_eq ?_
  rw [Layout.frame,Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (S.width_pos i).le]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
