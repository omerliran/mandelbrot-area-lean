module

public import MandelbrotArea.RadialSumLogDiskDeterminant
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The angular mean of the multiplier resultant
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
public lemma jensen_list (l : List ℂ) (u : ℂ → ℂ) (a : 0 < r) :
    circleAverage (fun w ↦ Real.log ‖(l.map (fun z ↦ w-u z)).prod‖) 0 r =
      (l.map (fun z ↦ Real.log (max r ‖u z‖))).sum := by
  have h := congrArg Real.log
    (circle_product a Finset.univ (fun i : Fin l.length ↦ u (l.get i)))
  rw [Distortion.mean,Real.log_exp,
    Real.log_prod (fun i _ ↦ (a.trans_le (le_max_left _ _)).ne')] at h
  have e (g : ℂ → ℂ) : (l.map g).prod = ∏ i, g (l.get i) := by
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,Fin.prod_ofFn]
    rfl
  have b (g : ℂ → ℝ) : (l.map g).sum = ∑ i, g (l.get i) := by
    conv_lhs => rw [← List.ofFn_get l,List.map_ofFn,Fin.sum_ofFn]
    rfl
  simp only [e,b]
  exact h

/-- A fixed multiplier circle in the universal two-variable resultant. -/
@[expose] public def circle (n : ℕ) (r : ℝ) (c : ℂ) :=
  circleAverage (fun w ↦ Real.log ‖equation n w c‖) 0 r

public theorem circle_value (h : 0 < n) (a : 0 < r) (c : ℂ) :
    circle n r c =
      ((periodPoly c n).roots.map (fun z ↦ Real.log (max r ‖mulAt c z n‖))).sum := by
  simp only [circle,equation_product h,← Multiset.prod_map_toList,← Multiset.sum_map_toList]
  exact jensen_list _ (fun z ↦ mulAt c z n) a

end
end MandelbrotArea.Periods.RadialSum.LogDisk
