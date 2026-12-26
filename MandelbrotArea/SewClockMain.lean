module

public import MandelbrotArea.SewClockUndo
public import MandelbrotArea.SewClockMiddle
public import MandelbrotArea.SewClockCompact
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Splitting a segment at a forgotten center
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b y z w : ℂ} {K M U V W D : Set ℂ} {C : ℂ → ℂ}
  {γ η ρ ξ ν ι γ₁ η₁ : C(I,ℂ)} {L : ℝ → ℂ} {α β τ : ℝ}

/-- Split a capped segment at an intermediate contact whose center
has been forgotten. Only the middle segments need comparison. The
two copies of the common cap cancel through unmarked points. -/
public theorem CapJoin.split_at_cap (d : CapJoin M U V x y γ η ρ)
    (q : CapJoin M V W y z ρ ξ ν) (r : CapJoin M U W x z γ ι ν) (k : y ∉ M)
    (e : Same M ι (splice η ξ (d.finish.symm.trans q.start))) :
    Same M r.path (splice d.path q.path (d.one.trans q.zero.symm)) := by
  have a : ClearArc M γ := fun t l _ => d.first.miss t l
  have b : ClearArc M η := fun t _ _ => d.miss t
  have c : ClearArc M ξ := fun t _ _ => q.miss t
  have f : ClearArc M d.path := d.avoids
  have g : ClearArc M (splice ρ ξ q.start) :=
    splice_avoids (fun t l _ => q.first.miss t l) c q.start (by rw [q.start]; exact q.miss 0)
  have h : ClearArc M (backPath ν) :=
    fun t _ l => q.last.rev_miss t l
  have u : γ 1 ∉ M := by rw [d.start]; exact d.miss 0
  have v : d.path 1 ∉ M := by rwa [d.one]
  have w : splice ρ ξ q.start 1 ∉ M := by rw [splice_one]; exact q.miss 1
  have l : ∀ t, ρ t ∉ M := by
    intro t
    by_cases s : t = 0
    · rwa [s,d.last.start]
    exact d.last.miss t s
  have m := d.finish.symm.trans q.start
  have n : d.path 1 = splice ρ ξ q.start 0 :=
    (d.one.trans q.first.start.symm).trans (splice_zero q.start).symm
  have i := (a.join b d.start u).remove_cap c l d.meet q.start n
    ((splice_one d.start).trans m)
  have j := a.assoc b c d.start m u (d.miss 1)
  have o := a.refl.splice e.symm (d.start.trans (splice_zero m).symm) r.start u
  have t := f.assoc g h n q.meet v w
  exact (t.symm.trans (((i.trans j).trans o).splice h.refl _ r.meet
    (show splice d.path (splice ρ ξ q.start) n 1 ∉ M by rwa [splice_one n]))).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
