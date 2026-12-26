module

public import MandelbrotArea.LateAccessBasic
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Joining two ray prefixes by a straight segment
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {t : I}

/-- Traverse the first prefix, join the two tips, and reverse the second prefix.
Clamping each time separately keeps the path continuous as the two tips move. -/
@[expose] public def cross (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) : C(I,ℂ) :=
  ⟨fun t ↦
    let l := a (min (3*t.val) 1 * z.1)
    let r := b (min (3-3*t.val) 1 * z.2)
    l + (min (max 0 (3*t.val-1)) 1 : ℝ) * (r - l), by fun_prop⟩

public theorem cross_cont (a b : C(ℝ,ℂ)) : Continuous (cross a b) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [cross, ContinuousMap.coe_mk]
  fun_prop

public theorem cross_left (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) (q : 3*t.val ≤ 1) :
    cross a b z t = a (3*t.val*z.1) := by
  simp [cross, min_eq_left q, max_eq_left (sub_nonpos.mpr q)]

public theorem cross_right (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) (q : 2 ≤ 3*t.val) :
    cross a b z t = b ((3-3*t.val)*z.2) := by
  have u : 3-3*t.val ≤ 1 := by linarith
  have v : 1 ≤ max 0 (3*t.val-1) := le_max_of_le_right (by linarith)
  simp [cross, min_eq_left u, min_eq_right v]

public theorem cross_middle (a b : C(ℝ,ℂ)) (z : ℝ × ℝ) (p : 1 ≤ 3*t.val) (q : 3*t.val ≤ 2) :
    cross a b z t = a z.1 + ((3*t.val-1:ℝ):ℂ)*(b z.2 - a z.1) := by
  have u : 1 ≤ 3-3*t.val := by linarith
  have v : 3*t.val-1 ≤ 1 := by linarith
  simp [cross, min_eq_right p, min_eq_right u, max_eq_right (sub_nonneg.mpr p), min_eq_left v]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
