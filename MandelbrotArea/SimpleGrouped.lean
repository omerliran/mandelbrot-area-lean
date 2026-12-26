module

public import MandelbrotArea.SimpleRealization
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Every disjoint grouping period is a return period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c x y z : ℂ} {q r d e i j : ℕ} {S T V W : Set ℂ}

/-- A grouping period greater than one is always realized, including
the cases when many translates of the original return touch.
The new central filled set contains all translates in the central group. -/
public theorem Grouping.realize (g : Grouping c q S d x) (s : Level c q S T)
    (h : InfiniteReturns c) (p : 1 < d) :
    ∃ U V, Level c d U V ∧ piece c q S d 0 ⊆ filled ((quad c)^[d]) U ∧
      (d ≠ q → filled ((quad c)^[d]) U = saturation c d (piece c q S d 0)) := by
  by_cases ne : d = q
  · subst d
    refine ⟨S,T,s,?_,fun b ↦ (b rfl).elim⟩
    intro z l
    obtain ⟨i,j,e,m⟩ := mem_piece.mp l
    rw [Nat.mod_eq_of_lt j] at e
    rwa [e,tile_zero] at m
  have k := g.saturate s h ne
  have m : x ∈ piece c q S d 0 :=
    mem_piece.mpr ⟨0,s.pos,Nat.zero_mod _,by rw [tile_zero]; exact g.inside⟩
  obtain ⟨U,V,b,a⟩ :=
    realize_saturation h p (g.cycle s) k m (g.marked.resolve_left ne).eq
  exact ⟨U,V,b,by rw [a]; exact k.contains,fun _ ↦ a⟩

/-- In particular, no a priori choice of a simple return nest is
needed to realize the ordered disjoint grouping periods. -/
public theorem Grouped.level (b : Grouped c d) (h : InfiniteReturns c) (p : 1 < d) :
    HasLevel c d := by
  obtain ⟨q,S,T,x,s,g⟩ := b
  obtain ⟨U,V,u,_⟩ := g.realize s h p
  exact ⟨U,V,u⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
