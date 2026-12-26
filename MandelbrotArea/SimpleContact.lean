module

public import MandelbrotArea.SimpleArms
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
# The exact vertex period and contact rule for a successor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c x y z : ℂ} {q r d e i j : ℕ} {S T V W : Set ℂ}

/-- For a nontrivial grouping the vertex has exactly the group period.
A smaller period would place it in two disjoint groups. -/
public theorem Grouping.period (g : Grouping c q S d x) (s : Level c q S T)
    (ne : d ≠ q) : minimalPeriod (quad c) x = d := by
  have m := g.marked.resolve_left ne
  refine le_antisymm (m.minimalPeriod_le g.pos) (le_of_not_gt ?_)
  intro l
  have t := g.cycle s
  have a : x ∈ piece c q S d 0 :=
    mem_piece.mpr ⟨0,s.pos,Nat.zero_mod _,by rw [tile_zero]; exact g.inside⟩
  have b := t.move g.pos a (minimalPeriod (quad c) x)
  rw [zero_add,Nat.mod_eq_of_lt l,(isPeriodicPt_minimalPeriod _ _).eq] at b
  exact disjoint_left.mp (t.disjoint _ g.pos _ l (m.minimalPeriod_pos g.pos).ne) a b

/-- The group labels determine every pairwise intersection. -/
public theorem Grouping.meet (g : Grouping c q S d x) (s : Level c q S T)
    (a : i < q) (b : j < q) (l : i ≠ j) :
    tile c q S i ∩ tile c q S j =
      if i%d = j%d then {(quad c)^[i%d] x} else ∅ := by
  split
  · rename_i e
    have y : (quad c)^[i%d] x ∈ tile c q S i ∩ tile c q S j :=
      ⟨g.common a,by rw [e]; exact g.common b⟩
    exact (thin_pair s a b l).eq_singleton_of_mem y
  · rename_i e
    exact disjoint_iff_inter_eq_empty.mp
      (disjoint_left.mpr fun _ h k ↦ e (g.residue a b h k))

/-- The grouping of the next return is either trivial or is precisely
the previous grouping period. In the latter case the entire central
group sits inside the parent filled set. -/
public lemma consecutive (h : InfiniteReturns c)
    (a : Grouped c d) (u : Level c d V W) (s : Level c q S T) (l : d < q)
    (next : ∀ m, Grouped c m → d < m → q ≤ m) :
    Primitive c q S T ∨
      ∃ x, Grouping c q S d x ∧ minimalPeriod (quad c) x = d ∧
        1 < ‖deriv ((quad c)^[d]) x‖ ∧ piece c q S d 0 ⊆ filled ((quad c)^[d]) V := by
  obtain ⟨m,x,g⟩ := grouping s
  by_cases e : m = q
  · subst m
    exact .inl (primitive_of_grouping s g)
  have v : m = d := by
    rcases lt_trichotomy m d with b|b|b
    · exact (l.not_ge (Nat.le_of_dvd u.pos (g.dvd_larger s a b))).elim
    · exact b
    exact ((g.predecessor s e).1.not_ge (next m ⟨q,S,T,x,s,g⟩ b)).elim
  subst m
  obtain ⟨A,B,t,k,_⟩ := g.realize s h u.period
  have y := Envelope.unique t.pos t.restriction t.critical u.restriction u.critical
  rw [y] at k
  refine .inr ⟨x,g,g.period s e,?_,k⟩
  rw [(state _ _ _).2.deriv]
  exact all_repelling h g.pos (g.marked.resolve_left e).eq

end
end MandelbrotArea.Periods.Renorm.Coverage
