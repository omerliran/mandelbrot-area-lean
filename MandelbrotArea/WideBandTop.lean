module

public import MandelbrotArea.WideBandRank
public import MandelbrotArea.WideBandOutside
public import MandelbrotArea.WideBandMove
public import MandelbrotArea.WideBandPair
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Unique unordered pair above the threshold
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
  {k l : Lane S × Bool} {A B : Entry S}
  {G : Passage S}

namespace Passage

public theorem dominant (m : z ∈ E.padded) : E.top (E.start.lift z) := by
  intro Y d e
  obtain ⟨F,a,b⟩ := E.start.join Y (fun h => d (Side.arc_ext h.symm))
  have c : E ≠ F := fun h => e (b.symm.trans (congrArg finish h.symm))
  have v₀ := below m a.symm c
  rw [b] at v₀
  obtain ⟨k,l⟩ := above m
  exact ⟨lt_of_mul_lt_mul_left (v₀.trans k) (unfold_up m.1).le,
    lt_of_mul_lt_mul_left (v₀.trans l) (unfold_up m.1).le⟩

/-- At a collision the same deck map identifies both lifted ends.
Either order is possible, including when the two ranks coincide. -/
public theorem match_padded (m : z ∈ E.padded) (k : w ∈ F.padded)
    (c : E.start.chart z = F.start.chart w) :
    ∃ g : ℂ → ℂ, ClosedDeck S.proj g ∧ g (E.start.lift z) = F.start.lift w ∧
      ((g '' E.start.arc = F.start.arc ∧ g '' E.finish.arc = F.finish.arc) ∨
       (g '' E.start.arc = F.finish.arc ∧ g '' E.finish.arc = F.start.arc)) := by
  obtain ⟨g,d,r⟩ := E.start.orient.exchange F.start.orient.toEnds S.cover S.domain m.1 k.1 c.symm
  obtain ⟨G,a,b⟩ := E.carry d
  have t := top_move d (E.start.into m.1) a b (dominant m)
  change g (E.start.lift z) = F.start.lift w at r
  rw [r] at t
  refine ⟨g,d,r,?_⟩
  rcases top_pair t (dominant k) with ⟨h,l⟩|⟨h,l⟩
  · exact Or.inl ⟨congrArg Side.arc (a.symm.trans h),congrArg Side.arc (b.symm.trans l)⟩
  · exact Or.inr ⟨congrArg Side.arc (a.symm.trans h),congrArg Side.arc (b.symm.trans l)⟩

end Passage

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
