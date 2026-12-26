module

public import MandelbrotArea.SimpleLevel
public import MandelbrotArea.SimpleSubdisks
public import MandelbrotArea.SimpleFan
public import MandelbrotArea.SimpleSuccessor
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
# Realization and identification of the central filled set
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- No extra part of a genuine filled set survives if it lies inside
every neighborhood from the shrinking pullbacks. The entire-function
hull separates any single unwanted point by another test disk. -/
public lemma recover (s : Level c d U V) (a : U ⊆ W)
    (k : IsCompact K) (i : IsConnected K) (f : solid K ⊆ K)
    (m : K ⊆ filled ((quad c)^[d]) U)
    (small : ∀ B ψ, K ⊆ B → DiskMap ψ B →
      ∀ᶠ n : ℕ in atTop,
        closure (connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' W) 0) ⊆ B) :
    filled ((quad c)^[d]) U = K := by
  refine Subset.antisymm ?_ m
  intro x hx
  by_contra bad
  obtain ⟨B,ψ,u,j,_,t,_⟩ := separate_disk k i f isCompact_singleton
    (disjoint_singleton_right.mpr bad) i.nonempty.choose_spec
  obtain ⟨n,b⟩ := (small B ψ u t).exists
  have hit : filled ((quad c)^[d]) U ⊆
      connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' W) 0 :=
    s.connected.2.subset_connectedComponentIn s.critical (fun _ l ↦ a (l n))
  exact disjoint_singleton_right.mp j (b (subset_closure (hit hx)))

/-- A saturated cycle with a marked periodic vertex is realized by a
quadratic-like return whose filled set is exactly the saturation. -/
public theorem realize_saturation (h : InfiniteReturns c) (dp : 1 < d) (e : Cycle c d E)
    (s : Saturated c d E (saturation c d (E 0)))
    (m : p ∈ E 0) (f : (quad c)^[d] p = p) :
    ∃ U V, Level c d U V ∧ filled ((quad c)^[d]) U = saturation c d (E 0) := by
  let K := saturation c d (E 0)
  let C := ⋃ i : Ioo (0:ℕ) d, E i
  have k : IsCompact C := isCompact_iUnion fun i ↦ e.compact _ i.property.2
  have dis : Disjoint K C := by
    refine disjoint_left.mpr ?_
    intro x hx b
    obtain ⟨i,j⟩ := mem_iUnion.mp b
    exact disjoint_left.mp (s.disjoint i i.property.1 i.property.2) hx j
  obtain ⟨Z,ψ,sub,y,_,t,_⟩ := separate_disk s.compact s.connected s.full k dis
    (s.contains e.critical)
  have miss (j : ℕ) (l : 0 < j) (r : j < d) : Disjoint Z (E j) :=
    y.mono_right (subset_iUnion (fun i : Ioo (0:ℕ) d ↦ E i) ⟨j,l,r⟩)
  obtain ⟨W₀,W,b,⟨φ,bφ⟩,l,u,q,w,o,v⟩ := subdisks s.compact sub t
  have bw := s.contains.trans (b.trans (subset_closure.trans l))
  have small := fun B ψ (a : K ⊆ B) (j : DiskMap ψ B) ↦
    shrink h e s m f t miss bw u q w o a j
  obtain ⟨N,np,step⟩ := ((eventually_ge_atTop 2).and (small W₀ φ b bφ)).exists
  obtain ⟨D,i,last,chain,disks⟩ := v N np
  have depth : closure (connectedComponentIn ((((quad c)^[d])^[N]) ⁻¹' D (N-1)) 0) ⊆ D 0 := by
    rw [last]
    exact step.trans i
  obtain ⟨U,V,level,fill,z⟩ := window_level dp e s q
    (fun j p l ↦ (miss j p l).mono_left (subset_closure.trans w))
    (by omega) chain disks depth
  exact ⟨U,V,level,recover level z s.compact s.connected s.full fill small⟩

end
end MandelbrotArea.Periods.Renorm.Coverage
