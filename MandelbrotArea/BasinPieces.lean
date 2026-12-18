module

public import MandelbrotArea.PhaseDisks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Packing both inverse sheets

The critical source occupies the phase at time n. Every preceding
phase contains a univalent disk and its negative, which are disjoint
because the remaining iterate is injective on the disk.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open MeasureTheory
variable {φ ψ : ℂ → ℂ} {i j : ℕ}

@[expose] public def piece (c : ℂ) (n : ℕ) (U : Set ℂ) (ψ : ℂ → ℂ) (j : ℕ) :=
  if j = n then U else track c n U ψ j '' disk ∪ (-track c n U ψ j) '' disk

public structure Cover (c p : ℂ) (n : ℕ) (U V : Set ℂ) (φ ψ : ℂ → ℂ) : Prop
    extends Charts c n U V φ ψ where
  phase : Phase c p n
  basin : ∀ x ∈ V, Approaches c p (n+1) x

namespace Cover
variable (a : Cover c p n U V φ ψ)
include a

public lemma mirror_empty (l : i < n) :
    Disjoint (track c n U ψ i '' disk) ((-track c n U ψ i) '' disk) := by
  apply disjoint_left.mpr
  rintro z ⟨w,hw,rfl⟩ ⟨u,hu,t⟩
  rw [Pi.neg_apply] at t
  have e := a.toCharts.track_end l.le hw
  rw [← t] at e
  have m := a.toCharts.track_end l.le hu
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [h,iterate_succ_apply,quad,neg_sq,← quad,← iterate_succ_apply,← h,m] at e
  have v := a.target.bij.injOn hu hw e
  subst w
  exact a.toCharts.track_nonzero l hu (neg_eq_self.mp t)

public lemma arrives (l : i ≤ n) (t : z ∈ piece c n U ψ i) :
    Approaches c (point c p (i+1)) (n+1) z := by
  rw [piece] at t
  split_ifs at t with e
  · subst i
    obtain ⟨u,hu,rfl⟩ := a.source.bij.surjOn t
    rw [point,a.phase.cycle.fix]
    apply (Approaches.back 1).mp
    rw [iterate_one,a.equation _ hu]
    exact a.basin _ (a.target.bij.mapsTo (disk_square hu))
  apply Phase.in_phase l
  apply a.basin
  rcases t with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
  · rw [a.toCharts.track_end l hu]
    exact a.target.bij.mapsTo hu
  obtain ⟨k,h⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by omega)
  rw [Pi.neg_apply,h,iterate_succ_apply,quad,neg_sq,← quad,← iterate_succ_apply,
    ← h,a.toCharts.track_end l hu]
  exact a.target.bij.mapsTo hu

public lemma inside (l : i ≤ n) : piece c n U ψ i ⊆ closedBall (0:ℂ) 2 := by
  have e : IsPeriodicPt (quad c) (n+1) p := a.phase.cycle.fix
  exact fun _ t ↦ mem_closedBall_zero_iff.mpr ((a.arrives l t).bounded a.phase.cycle.mem
    (NeutralCycle.bounded a.phase.cycle.mem a.phase.cycle.pos (e.apply_iterate _)))

public lemma separate (t : i < j) (l : j ≤ n) :
    Disjoint (piece c n U ψ i) (piece c n U ψ j) :=
  disjoint_left.mpr fun _ u v ↦ a.phase.marked_distinct t l
    (tendsto_nhds_unique (a.arrives (by omega) u) (a.arrives l v))

public lemma mirror (l : i ≤ n) :
    AnalyticOnNhd ℂ (-track c n U ψ i) disk ∧ InjOn (-track c n U ψ i) disk :=
  ⟨fun _ hu ↦ (a.toCharts.track_analytic i _ hu).neg,
   fun _ hu _ hv t ↦ a.toCharts.track_inj l hu hv (neg_injective t)⟩

omit a in
public lemma measurable (b : AnalyticOnNhd ℂ f disk) (e : InjOn f disk) :
    MeasurableSet (f '' disk) :=
  ((DiskMap.of_bij b e.bijOn_image).openImage disk isOpen_ball Subset.rfl).measurableSet

public lemma measurable_piece (l : i ≤ n) : MeasurableSet (piece c n U ψ i) := by
  rw [piece]
  split
  · exact a.toCharts.source_open.measurableSet
  · exact (measurable (a.toCharts.track_analytic i) (a.toCharts.track_inj l)).union
      (measurable (a.mirror l).1 (a.mirror l).2)

end Cover

end
end MandelbrotArea.Periods.ReturnJet
