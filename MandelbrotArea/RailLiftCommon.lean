module

public import MandelbrotArea.RailLiftBasic

/-!
# Connectedness of the common trace and the trace with its roof
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {A B : Set ℂ} {γ η : C(I,ℂ)}

public theorem RailPair.lower_connected (p : RailPair A B γ η)
    (h : IsPreconnected A) : IsConnected (lowerTrace A γ η) := by
  have bottom : IsConnected A := ⟨⟨γ 0,p.left.start⟩,h⟩
  have left := bottom.union ⟨γ 0,p.left.start,mem_range_self 0⟩ (isConnected_range γ.continuous)
  rw [lowerTrace, ← union_assoc]
  exact left.union ⟨η 0,.inl p.right.start,mem_range_self 0⟩ (isConnected_range η.continuous)

public theorem RailPair.trace_connected (p : RailPair A B γ η)
    (h : IsPreconnected A) (k : IsPreconnected B) : IsConnected (railSet A B γ η) := by
  have top : IsConnected B := ⟨⟨γ 1,p.left.finish⟩,k⟩
  rw [railSet, union_right_comm]
  exact (p.lower_connected h).union ⟨γ 1,(lower_ends A γ η).1,p.left.finish⟩ top

end MandelbrotArea.Periods.Renorm.Coverage.Surface
