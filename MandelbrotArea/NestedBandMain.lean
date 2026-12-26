module

public import MandelbrotArea.NestedBandHeight
public import MandelbrotArea.NestedBandImage
public import MandelbrotArea.NestedBandLift
public import MandelbrotArea.NestedBandShift
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Reaching every point in the middle band
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {X Y : Side S}
  {a b c p q ε δ : ℝ} {α : Idx → ℝ} {f g F : ℂ → ℂ} {x y z : ℂ} {n : ℤ}
/-- Every representative in the middle heights of this strip
projects outside all the original disks. This includes the two
limiting lines of the specified interval. -/
public theorem ThinEnds.middle (h : ThinEnds B D α ε) (i : Idx)
    (l : α i ≤ z.im) (u : z.im ≤ 1-ε) :
    z ∈ band 1 ∩ D.strip i ⁻¹' B.region := by
  have e := (h.pos i).trans_le (h.le i)
  have a : z ∈ band 1 := ⟨(h.pos i).trans_le l,u.trans_lt (sub_lt_self _ e)⟩
  refine ⟨a,(B.outside _).mpr ?_⟩
  intro j k
  rcases h.fit j k with m|⟨w,v,b⟩
  · exact disjoint_left.mp (D.misses j) m (D.strip_in i a)
  have r : w ∈ band 1 :=
    band_thin ((h.le j).trans (h.small.le.trans (by norm_num))) v
  rcases D.height_pair i j a r b.symm with ⟨rfl,t⟩|t
  · exact v.2.not_ge (l.trans_eq t)
  exact (show z.im + w.im < 1 by linarith only [v.2,h.le j,u]).not_ge t.le

/-- The matched strip lift is injective and covers a complete
horizontal band. Its translation increment is an integral multiple
of the target period. -/
public theorem ThinEnds.full_strip [Fintype Idx] (h : ThinEnds B D α ε) (i : Idx) :
    ∃ (f : ℂ → ℂ) (n : ℤ), LowMatch B D i (α i) f ∧
      StripShift f 1 (B.width i) (n*D.width i) ∧ InjOn f (band 1) ∧
      {z : ℂ | α i ≤ z.im ∧ z.im ≤ 1-ε} ⊆ f '' band 1 := by
  obtain ⟨f,g⟩ := h.match_strip i
  obtain ⟨n,d⟩ := g.shift ((h.le i).trans_lt (h.small.trans (by norm_num)))
  have b := g.bij h.toNestedEnds
  exact ⟨f,n,g,d,b.injOn,fun _ a => b.surjOn (h.middle i a.1 a.2)⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
