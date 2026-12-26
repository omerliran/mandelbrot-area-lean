module

public import MandelbrotArea.NestedBandTrig
public import MandelbrotArea.NestedBandRank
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
# A dichotomy for the strip heights of a single physical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {X Y : Side S}
  {a b c p q ε δ : ℝ} {α : Idx → ℝ} {f g F : ℂ → ℂ} {x y z : ℂ} {n : ℤ}
public theorem Side.height_sum (X Y : Side S) (h : X.arc ≠ Y.arc) (m : z ∈ disk) :
    1 < (X.place z).im + (Y.place z).im := by
  apply strip_cot_sum (a := (X.place z).im) (b := (Y.place z).im)
    (X.orient.to_band m) (Y.orient.to_band m)
  rw [← X.rank_place m,← Y.rank_place m]
  exact X.rank_sum Y h m

public theorem Side.move_height (X : Side S) (d : ClosedDeck S.proj g) (m : z ∈ disk) :
    ((X.move d).place (g z)).im = (X.place z).im := by
  have b := d.map.bij.mapsTo m
  apply strip_cot_eq (a := ((X.move d).place (g z)).im) (b := (X.place z).im)
    ((X.move d).orient.to_band b) (X.orient.to_band m)
  rw [← (X.move d).rank_place b,← X.rank_place m]
  exact X.move_rank d m

/-- Coincident projections at any heights. The alternatives can
overlap in the upper half. -/
public theorem Layout.height_pair (S : Layout Idx) (i j : Idx)
    (a : x ∈ band 1) (b : y ∈ band 1) (e : S.strip i x = S.strip j y) :
    (i = j ∧ x.im = y.im) ∨ 1 < x.im + y.im := by
  let X := S.side i
  let Y := S.side j
  obtain ⟨g,d,p⟩ := X.orient.exchange Y.orient.toEnds S.cover S.domain a b e.symm
  change g (X.lift x) = Y.lift y at p
  have r := X.move_height d (X.into a)
  rw [p,X.placed a] at r
  by_cases s : (X.move d).arc = Y.arc
  · left
    rw [Side.arc_ext s,Y.placed b] at r
    exact ⟨Layout.label d s,r.symm⟩
  right
  have k := (X.move d).height_sum Y s (Y.into b)
  rwa [r,Y.placed b] at k

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
