module

public import MandelbrotArea.TracePairFlanks
public import MandelbrotArea.TracePairOpposite
public import MandelbrotArea.TracePairPrefix
public import MandelbrotArea.TracePairRails
public import MandelbrotArea.TracePairLists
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
# Disjoint flanks at a common middle point force a prior visit
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {Z' K' W' X X' : Set ℂ}

/-- The flanks have a common first stop. The intervening witness
only needs to miss that component through its comparison time. -/
public theorem LiftedLane.witness [Finite Idx] (d : LiftedLane E B x n U P G F J i Y)
    (e : T ∈ B.lifted P) (l : FirstOn E G J T α u) (r₀ : FirstOn E G J T β v)
    (j : s ∈ J) (g : s ∈ Ioo α β) (p : t ∈ Ioc (0:ℝ) 1)
    (m : Disjoint (E.rise G s '' Icc 0 t) T) :
    ∃ K, TraceWitness Y T (E.shortRails G α β u v) K (E.rise G s '' Icc 0 t)
      (E.rise G s t) := by
  have f := l.flanks r₀ (g.1.trans g.2) e
  obtain ⟨K,k⟩ := f.encloses d.recovers d.layout.proj d.layout.domain d.good
    d.sub (Layout.lifted_sub e)
  have a₀ := d.start.enter d.recovers d.layout d.apart d.sub f k
    (d.distinct e l) j g p m
  obtain ⟨c,a₁,a₂,w,w'⟩ := d.prefix j p a₀
  exact ⟨K,k.compact,k.inside,k.account (d.start.feet.mono_left (f.base d.sub)),
    l.short_away r₀,fun _ => f.repel d.recovers d.sub d.start.feet,c,a₁,m,a₂,w,w'⟩

/-- Two translated witnesses can share a middle point only if
their starting components coincide or a flank of one of them
has visited the starting component of the other. -/
public theorem PuncturedLayout.alternative (q : PuncturedLayout B U P)
    (l : Y ∈ B.lifted P) (r₀ : Z ∈ B.lifted P)
    (c : TraceWitness Y T W K X z) (d : TraceWitness Z T W' K' X' z)
    (a : Disjoint Y T) (b₀ : Disjoint Z T) (f : Disjoint W W') :
    Y = Z ∨ (Y ∩ W').Nonempty ∨ (Z ∩ W).Nonempty := by
  by_cases e : Y = Z
  · exact .inl e
  have v := q.disjoint l r₀ e
  by_cases h : Disjoint Y W'
  · by_cases g : Disjoint Z W
    · have m := q.miss l d.compact d.inside (d.other h a v)
      have n₀ := q.miss r₀ c.compact c.inside (c.other g b₀ v.symm)
      exact (c.crossing d m n₀ h f).elim
    exact .inr (.inr (not_disjoint_iff_nonempty_inter.mp g))
  exact .inr (.inl (not_disjoint_iff_nonempty_inter.mp h))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
