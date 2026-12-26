module

public import MandelbrotArea.InfiniteCoverageGroups
public import MandelbrotArea.PeriodCrossing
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
# Divisibility of the disjoint grouping periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c x y z : ℂ} {q r d e i j : ℕ} {S T V W : Set ℂ}

/-- Periods of the disjoint groups produced by genuine returns.
The original witness is retained even when its period is larger. -/
@[expose] public def Grouped (c : ℂ) (d : ℕ) : Prop :=
  ∃ q S T x, Level c q S T ∧ Grouping c q S d x

public lemma Cycle.move {E : ℕ → Set ℂ} (g : Cycle c d E) (l : i < d)
    (m : z ∈ E i) (j : ℕ) : (quad c)^[j] z ∈ E ((i+j)%d) := by
  induction j with
  | zero => simpa only [iterate_zero_apply,add_zero,Nat.mod_eq_of_lt l] using m
  | succ j ih =>
    rw [iterate_succ_apply']
    simpa only [Nat.mod_add_mod,add_assoc] using g.next _ (Nat.mod_lt _ g.pos) ih

public lemma Cycle.critical_at {E : ℕ → Set ℂ} (g : Cycle c d E) (j : ℕ) :
    (quad c)^[j] 0 ∈ E (j%d) := by
  simpa only [zero_add] using g.move g.pos g.critical j

/-- The critical orbit supplies all four corners of a crossing if two
grouping periods are incomparable under divisibility. -/
public theorem Grouped.dvd (a : Grouped c d) (b : Grouped c e) (lt : d < e) : d ∣ e := by
  obtain ⟨q,S,T,x,s,g⟩ := a
  obtain ⟨r,V,W,y,t,h⟩ := b
  have A := g.cycle s
  have B := h.cycle t
  by_contra ne
  have l := Nat.mod_lt e A.pos
  have p := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero ne)
  have first := A.critical_at (e+d)
  have last := B.critical_at (e+d)
  rw [Nat.add_mod_right] at first
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt lt] at last
  have dd := A.critical_at d
  have de := B.critical_at d
  have ee := B.critical_at e
  rw [Nat.mod_self] at dd ee
  rw [Nat.mod_eq_of_lt lt] at de
  have hit := cross (g.family s g.pos) (g.connected s g.pos).2
    (g.family s l) (g.connected s l).2 (h.family t h.pos) (h.connected t h.pos).2
    (h.family t lt) (h.connected t lt).2
    ⟨0,A.critical,B.critical⟩ ⟨_,A.critical_at e,ee⟩ ⟨_,dd,de⟩ ⟨_,first,last⟩
    (by rw [disjoint_iff_inter_eq_empty.mp (A.disjoint _ A.pos _ l p.ne)]
        exact subsingleton_empty)
  obtain ⟨u,w,v⟩ := hit
  exact disjoint_left.mp (B.disjoint _ B.pos _ lt A.pos.ne) w v

end
end MandelbrotArea.Periods.Renorm.Coverage
