module

public import MandelbrotArea.RootStepBasic

/-!
# Transport of square roots through marked homotopies
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {M : Set ℂ} {a x y : ℂ} {γ η : C(I,ℂ)}

public theorem RootStep.transfer (h : RootStep a γ x y) (s : Same M γ η) (n : a ∈ M) :
    RootStep a η x y := by
  obtain ⟨ρ,rfl,rfl,sq⟩ := h
  obtain ⟨F,c,start,finish,left,right,miss⟩ := s.square
  obtain ⟨H,d,q,-,l,r⟩ := boundary_lift (γ := ρ) (fun z => F z - a)
    (c.sub continuous_const)
    (fun u => by rw [start, sq])
    (fun u => by rw [left, sq])
    (fun u => by rw [right, sq])
    (fun z i j => sub_ne_zero.mpr fun e => miss z i j (e.symm ▸ n))
  refine ⟨⟨fun t => H (1,t), d.comp (continuous_const.prodMk continuous_id')⟩,
    l 1, r 1, fun t => ?_⟩
  exact (q (1,t)).trans (congrArg (fun z => z - a) (finish t))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
