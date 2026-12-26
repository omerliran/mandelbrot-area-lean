module

public import MandelbrotArea.SimpleLadder
public import MandelbrotArea.SimpleSeparate
public import MandelbrotArea.EscapingRegions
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
# Control of each pullback component by its boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

private lemma preimages_bounded (h : c ∈ M) (v : Bornology.IsBounded W) (n : ℕ) :
    Bornology.IsBounded ((quad c)^[n] ⁻¹' W) := by
  obtain ⟨R,t⟩ := isBounded_iff_forall_norm_le.mp v
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 2,?_⟩
  intro z hz
  by_contra! y
  have step (x : ℂ) (b : 2 < ‖x‖) : ‖x‖ < ‖quad c x‖ := by
    have u := norm_sub_norm_le (x^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at u
    unfold quad
    nlinarith [show ‖c‖ ≤ 2 from critical_bound h 0]
  have k (m : ℕ) : max R 2 < ‖(quad c)^[m] z‖ := by
    induction m with
    | zero => exact y
    | succ m ih =>
      rw [iterate_succ_apply']
      exact ih.trans (step _ ((le_max_right _ _).trans_lt ih))
  exact (k n).not_ge ((t _ hz).trans (le_max_left _ _))

/-- A bounded set is enclosed by every chart disk containing its
frontier and zero. The mark handles an empty frontier. -/
public lemma enclosed (bd : Bornology.IsBounded U)
    (m : (0:ℂ) ∈ V) (d : DiskMap φ V) (sub : frontier U ⊆ V) :
    closure U ⊆ V := by
  have k := bd.isCompact_closure.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure (s:=U))
  apply Subset.trans _ (Envelope.small_disk d (k.insert 0) (insert_nonempty _ _)
    (insert_subset m sub))
  intro x hx f df R _ l
  exact Complex.norm_le_of_forall_mem_frontier_norm_le bd
    df.diffContOnCl (fun _ i ↦ l _ (.inr i)) hx

/-- A critical pullback boundary is lifted from the target boundary,
and remains in the open component over a larger target. -/
public lemma rim_lift (t : Continuous g) (u : IsOpen W) (v : closure W ⊆ Z)
    (i : g 0 ∈ W) (m : x ∈ frontier (connectedComponentIn (g ⁻¹' W) 0)) :
    x ∈ connectedComponentIn (g ⁻¹' Z) 0 ∧ g x ∈ frontier W := by
  have h : MapsTo g (connectedComponentIn (g ⁻¹' W) 0) W :=
    connectedComponentIn_subset _ _
  have k := h.closure t
  have l := (isPreconnected_connectedComponentIn (F:=g ⁻¹' W) (x:=0)).closure
  have s : (0:ℂ) ∈ connectedComponentIn (g ⁻¹' W) 0 := mem_connectedComponentIn i
  refine ⟨l.subset_connectedComponentIn (subset_closure s)
    (k.mono_right v).subset_preimage m.1,?_⟩
  rw [u.frontier_eq]
  exact ⟨k m.1,disjoint_left.mp (Separation.frontier_piece (u.preimage t)) m⟩

/-- The component over a bounded target remains bounded. -/
public lemma bounded_stage (h : c ∈ M) (v : Bornology.IsBounded W) (d n : ℕ) :
    Bornology.IsBounded (connectedComponentIn ((((quad c)^[d])^[n]) ⁻¹' W) 0) := by
  rw [← iterate_mul]
  exact (preimages_bounded h v _).subset (connectedComponentIn_subset _ _)

end
end MandelbrotArea.Periods.Renorm.Coverage
