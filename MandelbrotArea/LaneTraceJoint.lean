module

public import MandelbrotArea.LaneTraceBasic

/-!
# Joint injectivity of capped lanes at open times
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface

open MandelbrotArea.Periods.Renorm.Coverage.Windows

variable {Idx : Type} {S : Layout Idx} {l k : Lane S} {u t r v : I} {a : Bool}

private theorem Gates.cap_ne_core (P : Gates S) (q : r ∈ Ioo (0 : I) 1) :
    (P.point l a).cap u t ≠ k.core v r := by
  intro e
  have m := ((P.point l a).cap_ok u P.apart).inside t
  rw [e] at m
  exact disjoint_left.mp (S.misses _) m ((core_region k v r).mpr q)

public theorem Gates.joint (P : Gates S) (s : t ∈ Ioo (0 : I) 1)
    (q : r ∈ Ioo (0 : I) 1) (e : P.path l u t = P.path k v r) :
    l = k ∧ u = v ∧ t = r := by
  rcases gate_times s with ⟨x,hx,rfl⟩ | ⟨a,x,hx,rfl⟩ <;>
    rcases gate_times q with ⟨y,hy,rfl⟩ | ⟨b,y,hy,rfl⟩
  · rw [P.at_core, P.at_core] at e
    obtain ⟨h,g,f⟩ := core_joint e
    exact ⟨h,g,congrArg (tipTime 1) f⟩
  · rw [P.at_core, P.at_cap] at e
    exact (P.cap_ne_core hx e.symm).elim
  · rw [P.at_cap, P.at_core] at e
    exact (P.cap_ne_core hy e).elim
  · rw [P.at_cap, P.at_cap] at e
    obtain ⟨h,g,f,j⟩ := (P.point l a).collision (P.point k b) P.apart hx e
    exact ⟨h,g,congr (congrArg gateTime f) j⟩

end MandelbrotArea.Periods.Renorm.Coverage.Surface
