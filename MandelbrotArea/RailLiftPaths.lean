module

public import MandelbrotArea.RailLiftBasic

/-!
# Path components of the lifted islands
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span

variable {B : Set ℂ} {P : ℂ → ℂ} {x y : ℂ}

public theorem islandAt_sub (P : ℂ → ℂ) (B : Set ℂ) (x : ℂ) :
    islandAt P B x ⊆ overIsland P B :=
  pathComponentIn_subset

public theorem islandAt_self (h : x ∈ overIsland P B) : x ∈ islandAt P B x :=
  mem_pathComponentIn_self h

public theorem islandAt_eq (h : y ∈ islandAt P B x) :
    islandAt P B y = islandAt P B x :=
  pathComponentIn_congr h

public theorem islandAt_path (h : x ∈ overIsland P B) : IsPathConnected (islandAt P B x) :=
  isPathConnected_pathComponentIn h

public theorem islandAt_apart (e : islandAt P B x ≠ islandAt P B y) :
    Disjoint (islandAt P B x) (islandAt P B y) :=
  disjoint_left.mpr fun _ h k => e ((islandAt_eq h).symm.trans (islandAt_eq k))

end MandelbrotArea.Periods.Renorm.Coverage.Surface
