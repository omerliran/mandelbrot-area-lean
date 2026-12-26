module

public import MandelbrotArea.ExactTurnOpen
public import MandelbrotArea.ExactTurnCollision
public import MandelbrotArea.ExactTurnConnect
public import MandelbrotArea.ExactTurnSlide
public import MandelbrotArea.ExactTurnCover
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
# A physical end lifts with exactly one turn
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {S T : Layout Idx} {i : Idx} {f g Q : ℂ → ℂ}
  {K U V W : Set ℂ} {x y z : ℂ} {p q h t r δ : ℝ} {n k j : ℤ}

/-- On the lower end both projections have precisely their period
fibers. The translated open images of a low band agree or are
disjoint, and cover a connected neighborhood of the lower end.
Consequently the increment divides one. -/
public theorem EndMap.one (d : EndMap S i f g p n) : n = 1 := by
  obtain ⟨r,h₁,h₀,l⟩ := d.small
  obtain ⟨t,a,c⟩ := d.cover h₁ h₀ l
  have e (k : ℤ) : slide (g '' band r) (S.width i) k = g '' band r ∨
      Disjoint (g '' band r) (slide (g '' band r) (S.width i) k) := by
    by_cases h : n ∣ k
    · exact .inl (d.slide_eq h₀ h)
    exact .inr (disjoint_left.mpr fun _ x y => h (d.divides h₀ x y))
  have b := in_one_slide (d.image_open h₀) a c e
  obtain ⟨z,w⟩ := (band_connected a).nonempty
  have y : n ∣ 1 := d.divides h₀ (b w) (b (band_translate w 1 _))
  have l₀ := Int.le_of_dvd (by decide : (0:ℤ) < 1) y
  exact le_antisymm l₀ (show 1 ≤ n from d.pos)

/-- A physical strip end in a layout lifts to a strip with exactly
one turn of the target when the source makes one turn. -/
public theorem StripEnd.one_turn (d : StripEnd f (S.island i) p)
    (a : MapsTo f (band 1) S.region) :
    ∃ g, StripShift g 1 p (S.width i) ∧ MapsTo g (band 1) (band 1) ∧
      (∀ z ∈ band 1, S.strip i (g z) = f z) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ > 0, MapsTo g (band δ) (band ε) := by
  obtain ⟨g,n,b,c,e,h,t⟩ := d.low.period_lift one_pos d.reg a d.pos d.step
  have u : EndMap S i f g p n := ⟨d,b,c,e,h,t⟩
  rw [u.one,Int.cast_one,one_mul] at c
  exact ⟨g,c,e,h,t⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
