module

public import MandelbrotArea.RimLiftBasic
import Mathlib.Tactic.Linarith

/-!
# One-sided strip height limits along a path with two low ends
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {X Y : Side S} {v : I → ℂ}

public theorem LowStart.limit (h : LowStart X v) :
    Tendsto (fun t => (X.place (v t)).im) (𝓝[>] (0:I)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨u,a,b⟩ := h ε p
  filter_upwards [Ioo_mem_nhdsGT a] with t m
  have l := b m
  have pos : 0 < (X.place (v t)).im := (X.orient.to_band l.1).1
  rw [Real.dist_eq,sub_zero,abs_of_pos pos]
  exact l.2

public theorem LowFinish.limit (h : LowFinish Y v) (w : X.arc ≠ Y.arc) :
    Tendsto (fun t => (X.place (v t)).im) (𝓝[<] (1:I)) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨u,a,b⟩ := h ε p
  filter_upwards [Ioo_mem_nhdsLT a] with t m
  have l := b m
  have top : (X.place (v t)).im < 1 := (X.orient.to_band l.1).2
  rw [dist_comm,Real.dist_eq,abs_of_pos (sub_pos.mpr top)]
  linarith only [X.height_sum Y w l.1,l.2]

end MandelbrotArea.Periods.Renorm.Coverage.Surface
