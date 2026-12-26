module

public import MandelbrotArea.SimpleWindow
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
# Converting a deep return into one-step strict nesting
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

public lemma window_step (j : ℕ) (b : j < N) : MapsTo (g^[j]) (window g D N) (D j) :=
  fun _ v ↦ mem_iInter₂.mp (connectedComponentIn_subset _ _ v) j (Finset.mem_range.mpr b)

public lemma in_window (p : IsPreconnected K) (z : 0 ∈ K) (act : MapsTo g K K)
    (inD : ∀ j < N, K ⊆ D j) : K ⊆ window g D N := by
  apply p.subset_connectedComponentIn z
  intro x m
  exact mem_iInter₂.mpr fun j l ↦ inD j (Finset.mem_range.mp l) (act.iterate j m)

/-- Strict nesting for one step follows by imposing the successively
larger target disks at the first N times. The last constraint controls
the zeroth time by the deep pullback estimate. -/
public theorem window_nesting (t : Continuous g) (np : 0 < N)
    (i : g 0 ∈ window g D N)
    (chain : ∀ j, j+1 < N → closure (D j) ⊆ D (j+1))
    (last : closure (connectedComponentIn ((g^[N]) ⁻¹' D (N-1)) 0) ⊆ D 0) :
    closure (connectedComponentIn (g ⁻¹' window g D N) 0) ⊆ window g D N := by
  let U := connectedComponentIn (g ⁻¹' window g D N) 0
  have s : MapsTo g U (window g D N) := connectedComponentIn_subset _ _
  have q : IsPreconnected U := isPreconnected_connectedComponentIn
  have z : (0:ℂ) ∈ U := mem_connectedComponentIn i
  have send (j) (l : j < N) : MapsTo (g^[j+1]) U (D j) := by
    intro x m
    rw [iterate_succ_apply]
    exact window_step j l (s m)
  have all : U ⊆ connectedComponentIn ((g^[N]) ⁻¹' D (N-1)) 0 := by
    have e := send (N-1) (by omega)
    rw [Nat.sub_add_cancel np] at e
    exact q.subset_connectedComponentIn z e.subset_preimage
  apply q.closure.subset_connectedComponentIn (subset_closure z)
  intro x hx
  refine mem_iInter₂.mpr fun j m ↦ ?_
  have l := Finset.mem_range.mp m
  cases j with
  | zero => exact last (closure_mono all hx)
  | succ j => exact chain j l ((send j (by omega)).closure (t.iterate _) hx)

end
end MandelbrotArea.Periods.Renorm.Coverage
