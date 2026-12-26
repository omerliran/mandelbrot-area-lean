module

public import MandelbrotArea.BoundaryTrailAdjacent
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
# Moving from a common inner target to the source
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

public lemma Weak.cut_marked (h : Weak b m n x ψ φ) (p : j+k < n) :
    (mark m j).eval x ∈ cut m x (ψ '' disk) k :=
  (cut_mark h.base.ne).mpr fun _ l =>
    image_mono b.inner_disk (h.early _ (by omega))

public lemma Weak.first_depth (h : Weak b m n x ψ φ)
    (s : cut m x (ψ '' disk) k ⊆ D) (t : FirstOut m x D d) :
    n-k ≤ d := t.depth (fun _ p => s (h.cut_marked (by omega)))

/-- The terminal disks of the source and of a common inner disk
represent the same path class, provided the inner disk contains a
fixed cut and the orbit has enough steps left beyond that cut. -/
public theorem Weak.transfer (h : Weak b m n x ψ φ) (z : Exits m n J x ψ)
    (r : k+k+J+2 ≤ n) (p : 2 ≤ j) (q : j ≤ n)
    (a : Inner m x (ψ '' disk) (φ '' disk) D) (s : cut m x (ψ '' disk) k ⊆ D)
    (t : FirstOut m x D d) (v : FirstOut m x (ψ '' disk) e)
    (α : γ ∈ trails 0 ((mark m 1).eval x) (terminal m x D d))
    (β : η ∈ trails 0 ((mark m 1).eval x) (terminal m x (ψ '' disk) e)) :
    JoinedIn (ratioPaths ((mark m 1).eval x) ((mark m j).eval x)) γ η := by
  have ne := h.base.ne
  have y : 0 ∈ cut m x (ψ '' disk) k := by
    simpa [mark_zero] using h.cut_marked (j := 0) (k := k) (by omega)
  obtain ⟨C,c0,ck,B,P⟩ := h.inner.chain a ne s y (h.cut_marked (by omega))
  have step (i : ℕ) (l : i ≤ k) (u : ℕ) (w : FirstOut m x (C i) u) (θ : C(I,ℂ))
      (o : θ ∈ trails 0 ((mark m 1).eval x) (terminal m x (C i) u)) :
      JoinedIn (ratioPaths ((mark m 1).eval x) ((mark m j).eval x)) γ θ := by
    induction i generalizing u θ with
    | zero =>
      have bound := h.first_depth (B _ l).2 w
      rw [c0] at w o
      exact t.adjacent w ne a a Subset.rfl a.nest z (by omega) (by omega) p q α o
    | succ i ih =>
      have li : i ≤ k := by omega
      obtain ⟨w₁,w₂⟩ := P i l
      obtain ⟨u',w'⟩ := first_out z (B _ li).1.sub
      have bound := h.first_depth (B _ li).2 w'
      obtain ⟨θ',o'⟩ := w'.path ne (B _ li).1 (by omega)
      have bound' := h.first_depth (B _ l).2 w
      exact (ih li u' w' θ' o').trans (w'.adjacent w ne (B _ li).1 (B _ l).1 w₁ w₂ z
        (by omega) (by omega) p q o' o)
  have depth : n ≤ e := v.depth (fun _ l => image_mono b.inner_disk (h.early _ l))
  obtain ⟨v',e'⟩ := v.cut (i := k) ne (by omega)
  apply step k le_rfl (e-k)
  · rwa [ck]
  rwa [ck,e']

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
