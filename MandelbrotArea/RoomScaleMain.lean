module

public import MandelbrotArea.RoomScaleExist
public import MandelbrotArea.RoomScaleBall
public import MandelbrotArea.RoomScaleDrop
public import MandelbrotArea.RoomScaleInside
public import MandelbrotArea.RoomScaleCut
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
# Comparing the folded source with the outer test disks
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
  {ε α β s u v a b w : ℝ} {N : ℕ} {e : ℂ}
  {B C : ℝ} {L : ℕ} {c : Idx → ℝ}

/-- An entire band of the initial strip projects strictly above the
height reached by the doubled source. -/
public theorem ThinEnds.above [Fintype Idx] (a₀ : ThinEnds S T c ε)
    (d : RoomCut (S.width i) h r N L) (b₀ : ε ≤ clearance N/4)
    (u₀ : z ∈ ball (hline h a) r) :
    ∃ y ∈ band (1/2), (1-clearance N)*h < y.im ∧ T.strip i y = S.strip i z := by
  obtain ⟨f,g,j⟩ := a₀.window i
  obtain ⟨k,u,v⟩ := d.ball u₀
  obtain ⟨l,w⟩ := d.drop ((a₀.pos i).trans_le (a₀.le i)) b₀ u v
  exact ⟨f z,⟨(g.into k).1,(j.upper k).trans
    ((add_le_add (a₀.le i) le_rfl).trans_lt w)⟩,
    l.trans_le (j.lower k),g.over z k⟩

/-- The physical strip with doubled period reaches at most the
reduced height, including its entire boundary level. -/
public theorem StripEnd.below [Fintype Idx] (a₀ : ThinEnds S T c ε)
    (d : RoomCut (S.width i) h r N L)
    (e₀ : StripEnd f (T.island i) (2*S.width i))
    (v₁ : MapsTo f (band 1) T.region) :
    ∀ x ∈ closure (filledStrip f (T.island i) h),
      x ∈ T.island i ∨
        ∃ z : ℂ, 0 < z.im ∧ z.im ≤ (1-clearance N)*h ∧ T.strip i z = x := by
  obtain ⟨g,l,m,e,u⟩ := e₀.one_turn v₁
  have q₀ : LowShift g (2*S.width i) (T.width i) := ⟨l,m,u⟩
  have w : 2*T.width i ≤ 2*S.width i := by linarith only [(a₀.width i).2]
  have b (z : ℂ) (b₁ : 0 < z.im) (b₂ : z.im ≤ h) :
      ∃ y : ℂ, 0 < y.im ∧ y.im ≤ (1-clearance N)*h ∧ T.strip i y = f z := by
    have k : z ∈ band 1 := ⟨b₁,b₂.trans_lt (d.half.trans (half_lt_self one_pos))⟩
    exact ⟨g z,(m k).1,q₀.deficit w d.half.le d.deficit b₁ b₂,e z k⟩
  rw [e₀.closure_eq d.pos d.half]
  rintro _ ((k|⟨z,m,rfl⟩)|⟨v,rfl⟩)
  · exact .inl k
  · exact .inr (b z m.1 m.2.le)
  exact .inr (b _ (by rw [hline_im]; exact d.pos) (hline_im _ _).le)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
