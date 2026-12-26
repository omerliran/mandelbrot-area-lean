module

public import MandelbrotArea.BoundaryTrailCuts
public import MandelbrotArea.BoundaryTrailInner
public import MandelbrotArea.BoundaryTrailCross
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

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Chaining central intersections by consecutive pullbacks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {u : Ultrafilter ℂ}
  {P Q : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)}

public lemma Inner.at_depth (h : Inner m x E V E) (v : dyn x m ≠ 0)
    (p : 0 ∈ cut m x E k) (l : i ≤ k) : Inner m x E V (cut m x E i) := by
  refine ⟨h.degree,h.cut_round v ?_,cut_sub,?_⟩
  · intro j _ q
    have u := (cut_mark (i := k) (j := 0) (Y := E) v).mp (by simpa [mark_zero] using p)
    simpa using u j (q.trans l)
  rw [← h.next]
  exact cut_mono Subset.rfl (Nat.le_succ _)

/-- Interpolate between a common disk D and a deep return disk by
intersections. Consecutive terms differ by at most one pullback. -/
public theorem Inner.chain (h : Inner m x E V E) (w : Inner m x E V D)
    (v : dyn x m ≠ 0) (t : cut m x E k ⊆ D)
    (p : 0 ∈ cut m x E k) (q : (mark m 1).eval x ∈ cut m x E k) :
    ∃ C : ℕ → Set ℂ, C 0 = D ∧ C k = cut m x E k ∧
      (∀ i ≤ k, Inner m x E V (C i) ∧ cut m x E k ⊆ C i) ∧
      ∀ i < k, C (i+1) ⊆ C i ∧ E ∩ (normalized m x) ⁻¹' C i ⊆ C (i+1) := by
  let C (i : ℕ) := connectedComponentIn (D ∩ cut m x E i) 0
  have deep := h.at_depth v p le_rfl
  have e (i : ℕ) : C i ⊆ D ∩ cut m x E i := connectedComponentIn_subset _ _
  have u (i) (l : i ≤ k) : cut m x E k ⊆ C i :=
    deep.disk.connected.subset_connectedComponentIn p (subset_inter t (cut_mono Subset.rfl l))
  have a (i) (l : i ≤ k) : Inner m x E V (C i) :=
    w.inter (h.at_depth v p l) v (t p) (cut_mono Subset.rfl l p) (u i l q)
  refine ⟨C,Subset.antisymm ((e _).trans inter_subset_left) ?_,
    Subset.antisymm ((e _).trans inter_subset_right) (u _ le_rfl),
    fun i l => ⟨a i l,u i l⟩,?_⟩
  · apply w.disk.connected.subset_connectedComponentIn (t p)
    rw [cut_zero]
    exact subset_inter Subset.rfl w.sub
  intro i l
  have ai := a i l.le
  refine ⟨connectedComponentIn_mono _ (inter_subset_inter_right _ (cut_mono Subset.rfl
    (Nat.le_succ _))),?_⟩
  have first : normalized m x 0 ∈ C i := by
    simpa [mark_next v,mark_zero] using u _ l.le q
  have pull : Round (E ∩ (normalized m x) ⁻¹' C i) := by
    have key := ai.next 0
    rw [cut_zero] at key
    rw [← key]
    apply ai.cut_round v
    intro j t b
    rw [show j = 1 by omega]
    exact u _ l.le q
  apply pull.connected.subset_connectedComponentIn ⟨cut_sub p,first⟩
  intro z b
  refine ⟨(e i (ai.nest b)).1,?_⟩
  rw [h.next]
  exact ⟨b.1,(e i b.2).2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
