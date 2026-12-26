module

public import MandelbrotArea.StripEndUniform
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
# The two exteriors and their common interior marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
variable {Idx : Type} {B D S : Layout Idx} {i j : Idx} {U V K L : Set ℂ}
  {f g F P C : ℂ → ℂ} {x y z : ℂ} {γ β : I → ℂ} {H : I × I → ℂ}
  {A : I × ℂ → ℂ}

/-- One distinguished interior point in each physical disk. -/
@[expose] public def Layout.marks (S : Layout Idx) : Set ℂ :=
  range (fun i => S.chart i 0)

/-- Nested disks with common interior marks. The larger disks
belong to the first layout. -/
public structure NestedEnds (B D : Layout Idx) : Prop where
  apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j))
  inside : ∀ i, D.island i ⊆ B.island i
  same : ∀ i, B.chart i 0 = D.chart i 0

/-- Motion of a compact trace off all holes, relative to a fixed
compact subset of the exterior. -/
public structure Clearance (S : Layout Idx) (K L : Set ℂ) (A : I × ℂ → ℂ) : Prop where
  cont : Continuous A
  start : ∀ z, A (0,z) = z
  fixed : ∀ t, ∀ z ∈ L, A (t,z) = z
  avoid : ∀ t, ∀ z ∈ K, A (t,z) ∉ S.marks
  finish : ∀ z ∈ K, A (1,z) ∈ S.region

public theorem Layout.outside (S : Layout Idx) (x : ℂ) :
    x ∈ S.region ↔ ∀ i, x ∉ S.island i := by
  rw [← notMem_compl_iff,S.holes]
  simp [Layout.island]

public theorem Layout.center_in (S : Layout Idx) (i : Idx) :
    S.chart i 0 ∈ S.island i :=
  mem_image_of_mem _ (mem_closedBall_self zero_le_one)

public theorem Layout.avoids_marks (S : Layout Idx) : Disjoint S.region S.marks := by
  apply disjoint_left.mpr
  rintro _ h ⟨i,rfl⟩
  exact (S.outside _).mp h i (S.center_in i)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
