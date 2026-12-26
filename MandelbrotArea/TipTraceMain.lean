module

public import MandelbrotArea.TipTraceProject
public import MandelbrotArea.TipTraceApply
public import MandelbrotArea.TipTraceBuild
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Keeping the physical endpoints of the first tip track
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {K L : Set ℂ} {H F : I × I → ℂ} {f : ℂ → ℂ} {A : I × ℂ → ℂ}

/-- In addition to the two given middles, clearance preserves the
marked homotopy class of the track joining their initial tips. -/
public theorem TipSquare.pool_track [Fintype Idx]
    (t : TipSquare S.marksᶜ (S.pool i r) (S.pool k r) η ξ F)
    (a : ∀ u, η u ∈ S.region) (b : ∀ u, ξ u ∈ S.region)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) :
    ∃ H, ∃ v : TipSquare S.region (S.pool i r) (S.pool k r) η ξ H,
      Same S.marks t.track v.track := by
  have l := (isCompact_range η.continuous).union (isCompact_range ξ.continuous)
  have c : Disjoint (range F) S.marks :=
    disjoint_left.mpr (by rintro _ ⟨u,rfl⟩; exact t.inside u)
  obtain ⟨f,h⟩ := S.track_clear d p q (isCompact_range t.cont) c l
    (union_subset (range_subset_iff.mpr a) (range_subset_iff.mpr b))
  exact t.apply_clear h

/-- Clearing on the target suffices. The initial-tip track after
clearance lifts with both original physical endpoints fixed. -/
public theorem TipSquare.clear_project [Fintype Idx]
    (t : TipSquare ((P ∘ quad x)^[j] ⁻¹' S.marks)ᶜ ((P ∘ quad x)^[j] ⁻¹' S.pool i r)
      ((P ∘ quad x)^[j] ⁻¹' S.pool k r) η ξ F)
    (a : ∀ u, (P ∘ quad x)^[j] (η u) ∈ S.region)
    (b : ∀ u, (P ∘ quad x)^[j] (ξ u) ∈ S.region)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r ≤ 1/2) (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) :
    ∃ H, ∃ χ : C(I,ℂ), TipSquare S.region (S.pool i r) (S.pool k r) ((projectPath x P)^[j] η)
      ((projectPath x P)^[j] ξ) H ∧ χ 0 = η 0 ∧ χ 1 = ξ 0 ∧
      ∀ u, (P ∘ quad x)^[j] (χ u) = H (u,0) := by
  obtain ⟨H,v,k⟩ := t.project.pool_track
    (fun u => by rw [project_iterate]; exact a u)
    (fun u => by rw [project_iterate]; exact b u) d p q
  rw [t.project_track] at k
  have v' : Same (labels m x) ((projectPath x P)^[j] t.track) v.track := by
    rw [← e]
    exact k
  obtain ⟨χ,l,jχ⟩ := c.lift_iterate pos j v'
  refine ⟨H,χ,v,l.zero.trans (t.start 0),l.one.trans (t.finish 0),?_⟩
  intro u
  exact (project_iterate x P j χ u).symm.trans (DFunLike.congr_fun jχ u)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
