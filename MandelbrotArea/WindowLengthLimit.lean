module

public import MandelbrotArea.WindowLengthReady
public import MandelbrotArea.WindowLengthCost
public import MandelbrotArea.WindowLengthDecomp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-!
# Bound the omitted length by the area of flat patches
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

namespace Layout

public theorem flat_sub (S : Layout Idx) (i : Idx) : S.flat i ⊆ band 1 :=
  fun _ m => (flat_angle m).1

public theorem gap_patch_meas (S : Layout Idx) (i : Idx) : MeasurableSet (S.gapPatch i) :=
  (S.side i).image_meas (flat_meas (S.gap_meas i)) (S.flat_sub i) (S.flat_inj i)

public theorem flat_lower [Fintype Idx] (S : Layout Idx) (i : Idx) :
    π * Real.exp (-π) / 2 * volume.real (S.gap i) ≤ S.mass (S.gapPatch i) := by
  rw [← flat_cost (S.gap_meas i)]
  exact (S.side i).charge (flat_meas (S.gap_meas i)) (S.flat_sub i) (S.flat_inj i)
    (S.gap_inside i)

/-- Total length left uncovered after removing one unit at each endpoint. -/
public theorem omitted [Fintype Idx] (S : Layout Idx) :
    (∑ i, volume.real (S.gap i)) ≤ 4 * Real.exp π * Fintype.card Idx := by
  have b := S.sum_mass S.gapPatch S.gap_patch_meas S.gap_inside S.gap_apart
  apply le_of_mul_le_mul_left _ (show 0 < π * Real.exp (-π) / 2 by positivity)
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => S.flat_lower i)).trans
  apply b.trans
  rw [Real.exp_neg]
  apply le_of_eq
  field_simp
  ring

/-- Lower bound on the transverse mass of the full collection, with
one orientation per unoriented deck class. -/
public theorem retained [Fintype Idx] (S : Layout Idx) [Fintype (Lane S)] :
    (∑ i, S.width i) / 2 - 2 * Real.exp π * Fintype.card Idx ≤
      ∑ j : Lane S, (j.rep.span - 2) := by
  linarith only [S.horizontal,S.omitted]

end Layout

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
