module

public import MandelbrotArea.OmitBandCover
public import MandelbrotArea.OmitBandFamily
public import MandelbrotArea.OmitBandPeriod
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
# Testing all accessible sheets at the cost of the remaining width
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
  {Y : ℂ → ℂ}

/-- One common physical test for every accessible sheet and every
unprescribed passage starting over this label. -/
public theorem Layout.sheet_cost (i : Idx)
    (f : (sheetSet Q (S.side i) r a₀).Finite)
    (b : (sheetSet Q (S.side i) r a₀).ncard ≤ n)
    (c : Differentiable ℂ Y)
    (u : ∀ G, FromMark Q G (S.side i) r a₀ → PhysicalSheet S Y G ∧
      StripMap (G ∘ (S.side i).lift)) (R : Set (Lane S × Bool)) :
    ∃ V, StripCost V ((n:ℝ) * volume.real (S.rest i R)) ∧
      ∀ G, FromMark Q G (S.side i) r a₀ →
        StripTest (G ∘ (S.side i).lift) (S.freeStrips i R) V := by
  let := f.fintype
  obtain ⟨U,m,p⟩ := sheet_family Q (S.side i) r a₀
  have h := permutes_of_complete m p
  have a (l) := (u _ (m l)).2
  obtain ⟨V,t,w⟩ := Layout.free_cost a h c (fun l _ e =>
    ((u _ (m l)).1.over _ ((S.side i).into e)).trans ((S.side i).cover e).symm) R
  refine ⟨V,t.mono (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg),fun G g => ?_⟩
  · rw [← Set.fintypeCard_eq_ncard] at b
    exact_mod_cast b
  obtain ⟨l,k⟩ := p _ g
  exact (w l).from_eq (S.free_sub i R) (fun _ q => k ((S.side i).into q)) (u _ g).2

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
