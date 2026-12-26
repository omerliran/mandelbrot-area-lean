module

public import MandelbrotArea.SimpleOrder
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

/-!
# An actual return cannot cross the next grouping period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c x y z : ℂ} {q r d e i j : ℕ} {S T V W : Set ℂ}

/-- Even a return whose translates overlap has its full period dividing
every grouping period strictly above its own grouping period. -/
public theorem Grouping.dvd_larger (g : Grouping c q S d x) (s : Level c q S T)
    (b : Grouped c e) (lt : d < e) : q ∣ e := by
  have div : d ∣ e := Grouped.dvd ⟨q,S,T,x,s,g⟩ b lt
  rcases g.marked with eq|per
  · rwa [← eq]
  obtain ⟨r,V,W,y,t,h⟩ := b
  have B := h.cycle t
  by_contra ne
  have p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ne)
  have l := Nat.mod_lt e s.pos
  have contact := g.common l
  rw [Nat.mod_mod_of_dvd e g.divides,Nat.mod_eq_zero_of_dvd div,iterate_zero_apply] at contact
  have H := ((Envelope.central s).union (tile_family s l.le))
  have C := s.connected.2.union x g.inside contact (tile_conn s (e%q)).2
  have I := (h.family t h.pos).inter (h.connected t h.pos).2 H C
  have ret := B.critical_at e
  rw [Nat.mod_self] at ret
  have visit : (quad c)^[e] 0 ∈ tile c q S (e%q) := s.visit e
  obtain ⟨u,⟨u0,_⟩,left,right⟩ := isPreconnected_closed_iff.mp I
    _ _ (Envelope.central s).finite.isClosed (tile_family s l.le).finite.isClosed
    inter_subset_right ⟨0,⟨B.critical,.inl s.critical⟩,s.critical⟩ ⟨_,⟨ret,.inr visit⟩,visit⟩
  have ex : u = x := s.thin _ p l ⟨left,right⟩ ⟨g.inside,contact⟩
  subst u
  have ux := B.move B.pos u0 d
  rw [zero_add,Nat.mod_eq_of_lt lt,per.eq] at ux
  exact disjoint_left.mp (B.disjoint _ B.pos _ lt g.pos.ne) u0 ux

/-- No skipped levels from crossed returns occur in the passage from
an actual restriction at a grouping period to its predecessor. -/
public theorem Grouping.predecessor (g : Grouping c q S d x) (s : Level c q S T)
    (ne : d ≠ q) : d < q ∧ ∀ e, Grouped c e → d < e → q ≤ e := by
  refine ⟨lt_of_le_of_ne (Nat.le_of_dvd s.pos g.divides) ne,?_⟩
  intro e b l
  exact Nat.le_of_dvd (g.pos.trans l) (g.dvd_larger s b l)

/-- Keep the return and contact data on the unbounded sequence. -/
public theorem unbounded_grouped (a : InfiniteReturns c) :
    ∃ᶠ d : ℕ in atTop, Grouped c d := by
  refine frequently_atTop.mpr fun m ↦ ?_
  obtain ⟨N,h⟩ := high_periods a m
  obtain ⟨q,b,S,T,s⟩ := frequently_atTop.mp (infinite_iff.mp a) (max N (m+1))
  obtain ⟨d,x,g⟩ := grouping s
  refine ⟨d,?_,q,S,T,x,s,g⟩
  rcases g.marked with e|e
  · omega
  have t : x ∈ tower c q S := ⟨0,s.pos,by rw [tile_zero];exact g.inside⟩
  exact le_of_not_gt fun l ↦ h.self_of_nhds q (le_trans (le_max_left _ _) b)
    S T s x t d g.pos l.le e

end
end MandelbrotArea.Periods.Renorm.Coverage
