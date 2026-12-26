module

public import MandelbrotArea.SimpleRim
public import MandelbrotArea.SimpleAvoid
public import MandelbrotArea.SimpleTransfer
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
# Uniform shrinking of central pullbacks to the saturation
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- For each chart disk containing the saturation, the closures of all
sufficiently deep central pullbacks of W lie in that disk. W itself is
fixed in advance and has a larger chart avoiding the other groups. -/
public theorem shrink (h : InfiniteReturns c) (e : Cycle c d E)
    (s : Saturated c d E (saturation c d (E 0)))
    (m : p ∈ E 0) (f : (quad c)^[d] p = p)
    (t : DiskMap ψ Z) (miss : ∀ i, 0 < i → i < d → Disjoint Z (E i))
    (b : E 0 ⊆ W) (u : IsOpen W) (k : IsCompact (closure W)) (v : closure W ⊆ Z)
    (co : IsPreconnected (frontier W)) (a : saturation c d (E 0) ⊆ V)
    (j : DiskMap φ V) :
    ∀ᶠ n : ℕ in atTop,
      closure (connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' W) 0) ⊆ V := by
  obtain ⟨P,B,r,w,q,y,front⟩ := bridge h e m f b
    (fun i z l ↦ (miss i z l).mono_left v) u co
  have kb : IsCompact (frontier W) := k.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  have o : IsOpen Z := by
    rw [← t.bij.image_eq]
    exact t.openImage _ isOpen_ball Subset.rfl
  have o' : IsOpen V := by
    rw [← j.bij.image_eq]
    exact j.openImage _ isOpen_ball Subset.rfl
  have z : E 0 ⊆ Z := b.trans (subset_closure.trans v)
  have move := transfer (K:=saturation c d (E 0)) h.exceptional_mem.1 e.pos r o w
    (q.trans (sdiff_subset_sdiff_left v)) y kb front
    (fun n x hx eq ↦ protected_fiber e t z miss n ⟨hx,show ((quad c)^[d])^[n] x ∈ E 0 from
      eq.symm ▸ m⟩)
  obtain ⟨ε,ep,l⟩ := s.compact.exists_thickening_subset_open o' a
  filter_upwards [move ε ep] with n near
  apply enclosed (bounded_stage h.exceptional_mem.1 (k.isBounded.subset subset_closure) d n)
    (a (s.contains e.critical)) j
  intro x hx
  have g : ((quad c)^[d])^[n] 0 ∈ W := b ((e.return_piece e.pos).iterate n e.critical)
  have g' : Continuous ((quad c)^[d]) := cont_point c d
  obtain ⟨i,j⟩ := rim_lift (g'.iterate n) u v g hx
  exact l (Metric.mem_thickening_iff.mpr (near x i j))

end
end MandelbrotArea.Periods.Renorm.Coverage
