module

public import MandelbrotArea.RailAvoidBasic

/-!
# Equal transport signs give roots at every tested puncture
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {K U V T : Set ℂ} {C R : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

public theorem RailPair.tested (h : RailPair U V γ η)
    (n : Disjoint (railSet U V γ η) T)
    (u : HasBranches T U C) (v : HasBranches T V R)
    (e : railSigns T C R γ = railSigns T C R η) :
    ∀ z ∈ T, RootOn z (railSet U V γ η) := by
  intro z hz
  apply h.root (disjoint_right.mp n hz) (u z hz) (v z hz)
  simpa only [railSigns, mem_ofPred_eq, hz, true_and] using Set.ext_iff.mp e z

public theorem ClosedChart.preconnected {g : ℂ → ℂ} (d : ClosedChart g K) :
    IsPreconnected K := by
  rw [← d.image]
  exact (convex_closedBall _ _).isPreconnected.image g d.reg.continuousOn

end MandelbrotArea.Periods.Renorm.Coverage.Surface
