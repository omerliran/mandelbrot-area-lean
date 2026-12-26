module

public import MandelbrotArea.HoleLayoutPort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

public import Ray.Dynamics.Multiple
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import MandelbrotArea.StripCollarWind
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Topology.MetricSpace.Thickening
public import MandelbrotArea.DiskCoverExistence

/-!
# An extra label supplies all collar separation data
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {U V W : Set ℂ} {P C f g : ℂ → ℂ}
  {R ε s t r : ℝ} {i j : Idx} {x y z : ℂ}
  {D : Holes Idx}

namespace Holes

public theorem extra_label [Fintype Idx] (h : 3 ≤ Fintype.card Idx) (i j : Idx) :
    ∃ m, i ≠ m ∧ j ≠ m := by
  have b : ({i,j} : Finset Idx).card ≤ 2 := by
    simpa using Finset.card_insert_le i ({j} : Finset Idx)
  obtain ⟨m,-,d⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (b.trans_lt (show 2 < (Finset.univ : Finset Idx).card by
      rw [Finset.card_univ]; exact h))
  refine ⟨m,fun e => d ?_,fun e => d ?_⟩ <;> simp [e]

public theorem Room.collars [Fintype Idx] (h : D.Room r) (n : 3 ≤ Fintype.card Idx) :
    Collars D.exterior D.chart (fun _ => r) (fun _ => Real.log r / (2*π)) :=
  ⟨h.port,fun _ _ d => h.disjoint d,extra_label n⟩

public theorem Room.nonempty (h : D.Room r) (i : Idx) : D.exterior.Nonempty := by
  obtain ⟨z,m⟩ := (band_connected (h.port i).thick).nonempty
  exact ⟨_,(h.port i).wind_into m⟩

end Holes

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
