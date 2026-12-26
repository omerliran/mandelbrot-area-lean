module

public import MandelbrotArea.LiftedVisitLane
public import MandelbrotArea.LiftedVisitStop
public import MandelbrotArea.LiftedVisitTrace
public import MandelbrotArea.LiftedVisitEnds
public import MandelbrotArea.LiftedVisitOrder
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
# Intermediate visits are accounted for by the two flanks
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

/-- Up to first arrival on the same lifted component, every island
visited by an intermediate leaf is visited by at least one flank. -/
public theorem LiftedLane.between [Finite Idx] (d : LiftedLane E B x n U P G F J i Y)
    (e : T ∈ B.lifted P) (l : FirstOn E G J T α u) (r : FirstOn E G J T β v)
    (h : FirstOn E G J T s t) (b₀ : s ∈ Ioo α β) :
    E.met B P G s t ⊆ E.met B P G α u ∪ E.met B P G β v := by
  have f := l.flanks r (b₀.1.trans b₀.2) e
  obtain ⟨K,k⟩ := f.encloses d.recovers d.layout.proj d.layout.domain d.good
    d.sub (Layout.lifted_sub e)
  rintro Z ⟨z₀,w,⟨p,q⟩,z⟩
  rcases p.eq_or_lt with j|j
  · subst w
    rw [d.only_start h.good z₀ z]
    exact .inl (d.start_met l.good l.time.1.le)
  rcases q.eq_or_lt with j'|j'
  · subst w
    have c : Z = T := by
      by_contra a₀
      exact disjoint_left.mp (d.layout.disjoint z₀ e a₀) z h.stop
    rw [c]
    exact .inl (l.end_met e)
  have m := d.start.enter d.recovers d.layout d.apart d.sub f k (d.distinct e h)
    h.good b₀ ⟨j,q.trans h.time.2⟩ (h.before_disjoint j')
  have a₀ : E.rise G s w ∈ addedRegion K := m ⟨w,⟨j,le_rfl⟩,rfl⟩
  exact d.trace_visit e f k z₀ (d.layout.trace_hit z₀ k.compact k.inside z a₀.1)

/-- An arbitrary group need not attain either of its two extremes.
A finite sample of the visited objects has a finite set of witnesses. -/
public theorem between_all {X : Type} {L : ℝ → Set X} {V : Set ℝ}
    (c : ∀ s ∈ V, (L s).Finite ∧ (L s).ncard ≤ b)
    (h : ∀ α ∈ V, ∀ β ∈ V, ∀ s ∈ V, s ∈ Ioo α β → L s ⊆ L α ∪ L β) :
    (⋃ s ∈ V, L s).Finite ∧ (⋃ s ∈ V, L s).ncard ≤ 2*b := by
  have test : ∀ R ⊆ ⋃ s ∈ V, L s, R.Finite → R.ncard ≤ 2*b := by
    intro R u k
    have v : ∀ a ∈ R, ∃ s ∈ V, a ∈ L s := by
      intro a i
      obtain ⟨s,l,m⟩ := mem_iUnion₂.mp (u i)
      exact ⟨s,l,m⟩
    choose! g e f using v
    have p : g '' R ⊆ V := image_subset_iff.mpr (fun a i => e a i)
    have r : R ⊆ ⋃ s ∈ g '' R, L s :=
      fun a i => mem_iUnion₂.mpr ⟨g a,mem_image_of_mem g i,f a i⟩
    have j := between_bound (L := L) (fun s i => c s (p i))
      (fun a i z m s y => h a (p i) z (p m) s (p y)) (k.image g)
    exact (ncard_le_ncard r j.1).trans j.2
  have k : (⋃ s ∈ V, L s).Finite := by
    by_contra i
    obtain ⟨R,r,f,e⟩ := Set.Infinite.exists_subset_ncard_eq i (2*b+1)
    exact Nat.not_succ_le_self _ (e ▸ test R r f)
  exact ⟨k,test _ (Subset.refl _) k⟩

/-- Common termination bounds the total alphabet of earlier visits
by twice the bound along one leaf, even on an arbitrary base set. -/
public theorem LiftedLane.all_visits [Finite Idx] {V : Set ℝ} {τ : ℝ → ℝ}
    (d : LiftedLane E B x n U P G F J i Y) (e : T ∈ B.lifted P)
    (f : ∀ s ∈ V, FirstOn E G J T s (τ s))
    (c : ∀ s ∈ V, (E.met B P G s (τ s)).Finite ∧ (E.met B P G s (τ s)).ncard ≤ b) :
    (⋃ s ∈ V, E.met B P G s (τ s)).Finite ∧
    (⋃ s ∈ V, E.met B P G s (τ s)).ncard ≤ 2*b :=
  between_all (L := fun s => E.met B P G s (τ s)) c
    (fun a u r v s l => d.between e (f a u) (f r v) (f s l))

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
