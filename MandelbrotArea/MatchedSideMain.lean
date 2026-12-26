module

public import MandelbrotArea.MatchedSideHalf
public import MandelbrotArea.MatchedSideCos
public import MandelbrotArea.MatchedSideProbe
public import MandelbrotArea.MatchedSideExp
public import MandelbrotArea.MatchedSideLarge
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
# Testing a single point to transfer a long passage
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx}
  {X X' : Side B} {Y Y' : Side D} {α : Idx → ℝ} {ε : ℝ}
  {f g F G : ℂ → ℂ} {x y z : ℂ}
variable {R : Passage B} {T : Passage D}

/-- Near the middle level a small height displacement gives a
uniform lower bound on the rank at the original point. -/
public theorem Aligned.near_zero (m : Aligned F ε X Y) (e : ε ≤ 1/100)
    (h : MapsTo F disk disk) (a : x ∈ disk) (l : |Y.rank (F x)| < 1/400) :
    -(1/25) < X.rank x := by
  rw [Y.rank_place (h a)] at l
  rw [X.rank_place a]
  exact cot_change (X.orient.to_band a) (Y.orient.to_band (h a)) ((m _ a).trans e) l

/-- One physical point forces the base passage to be long.
A fixed threshold suffices regardless of how large the original
widths are. -/
public theorem Passage.matched.long [Fintype Idx] (m : Passage.matched F ε R T)
    (h : ThinEnds B D α ε) (a : Raises D.proj B.proj disk F) (e : ε ≤ 1/100)
    (u : 6 ≤ T.span) : 2 < R.span := by
  obtain ⟨z,k,v,w⟩ := T.probe (reach_six T.data.near_pos T.data.far u)
  obtain ⟨x,c,rfl⟩ := h.reach_zero a T.start k v
  have j := m.1.near_zero e a.into c (by rw [v,abs_zero]; norm_num)
  have r := m.2.near_zero e a.into c w
  exact reach_two R.data.near_pos (R.large_ratio c j r)

/-- Every sufficiently long later passage has a representative
in the original counted set of unoriented passages. -/
public theorem ThinEnds.base_lane [Fintype Idx] (h : ThinEnds B D α ε)
    (a : Raises D.proj B.proj disk F) (e : ε ≤ 1/100)
    (T : Passage D) (u : 6 ≤ T.span) :
    ∃ R : Passage B, Passage.matched F ε R T ∧ 2 < R.span ∧
      ∃ j : Lane B × Bool, R.related (Lane.oriented j) := by
  obtain ⟨R,m⟩ := h.original a T
  have w := m.long h a e u
  exact ⟨R,m,w,Lane.exhaustive R w⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
