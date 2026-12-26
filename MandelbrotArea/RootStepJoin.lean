module

public import MandelbrotArea.RootStepBasic
import Mathlib.Topology.Path

/-!
# Joining square roots across the seams of a capped path
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M U V : Set ℂ} {a x y w v p q : ℂ} {γ η ρ : C(I,ℂ)}

private theorem rootStep_splice (e : γ 1 = η 0)
    (l : RootStep a γ x w) (r : RootStep a η w y) :
    RootStep a (splice γ η e) x y := by
  obtain ⟨ξ,u,s,h⟩ := l
  obtain ⟨τ,t,z,k⟩ := r
  have j := s.trans t.symm
  refine ⟨splice ξ τ j, (splice_zero j).trans u, (splice_one j).trans z, ?_⟩
  intro i
  simp only [splice, Path.coe_toContinuousMap, Path.trans_apply]
  split
  · exact h _
  · exact k _

public theorem RootStep.join (d : CapJoin M U V p q γ η ρ)
    (l : RootStep a γ x w) (c : RootStep a η w v) (r : RootStep a ρ y v) :
    RootStep a d.path x y :=
  rootStep_splice d.meet (rootStep_splice d.start l c) r.rev

end MandelbrotArea.Periods.Renorm.Coverage.Surface
