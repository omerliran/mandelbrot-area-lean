module

public import MandelbrotArea.BaseShiftPeriod
public import MandelbrotArea.BaseShiftCarry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Translating passages by every integral period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {S : Layout Idx} {E F : Passage S} {X Y : Side S}
  {x y p q r s t a b u v : ℝ} {z w : ℂ} {V : Set ℝ} {h : ℝ → ℝ}
  {U W : Set ℂ} {f : ℂ → ℂ} {Λ : Type}
  {i j : Idx} {g : ℂ → ℂ} {n : ℤ}

namespace Passage

public theorem translate_lo (a : E.start = S.side i) (b : F.start = S.side i)
    (d : ClosedDeck S.proj g) (r₀ : g '' E.start.arc = F.start.arc)
    (r₁ : g '' E.finish.arc = F.finish.arc) (n : ℤ)
    (r : ∀ z ∈ disk, (S.side i).place (g z) = (S.side i).place z + (n:ℂ)*(S.width i:ℂ)) :
    F.lo = E.lo + n * S.width i := by
  have h : (0:ℂ) ∈ disk := mem_ball_self one_pos
  have j := slide d r₀ r₁ h
  rw [a,b,r _ h] at j
  have s : (n:ℝ)*S.width i = F.lo - E.lo := by
    simpa using congrArg Complex.re (add_left_cancel j)
  linarith only [s]

public theorem roll (a : E.start = S.side i) (n : ℤ) :
    ∃ F : Passage S, E.related F ∧ F.start = S.side i ∧ F.lo = E.lo + n * S.width i := by
  obtain ⟨g,d,l,r⟩ := S.translation i n
  obtain ⟨F,b,c⟩ := E.carry d
  have k : g '' E.start.arc = F.start.arc := by rw [b]; rfl
  have h : g '' E.finish.arc = F.finish.arc := by rw [c]; rfl
  have q : F.start = S.side i := Side.arc_ext (by rw [← k,a,l])
  exact ⟨F,⟨g,d,k,h⟩,q,translate_lo a q d k h n r⟩

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
