module

public import MandelbrotArea.BandCoverage
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The annular test from any standard window

Only one complete initial window is needed. The period sequence
may start after an arbitrary finite part of the itinerary.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open BlockData

public structure Relative (c : ℂ) (q m : ℕ → ℕ) : Prop where
  start : ∃ W : Window, W.Good ∧ c ∈ W.box ∧ W.q = q 0
  next : ∀ j, q (j+1) = q j * (m j + 1)
  bands : ∀ j, Band c (q j) (m j)

namespace Relative
variable {c : ℂ} {q m : ℕ → ℕ} (h : Relative c q m)
include h

public theorem realize : ∃ W, Realization c q m W := by
  let S (j : ℕ) := {U : Window // U.Good ∧ c ∈ U.box ∧ U.q = q j}
  have e (j : ℕ) (Y : S j) : ∃ Z : S (j+1), Refinement c Y.val Z.val (m j) := by
    have b := h.bands j
    have t : ‖mark c (q (j+1)) 1‖ ≤ 5/2 :=
      ((h.bands (j+1)).positions 0 (lt_of_lt_of_le (by decide) (h.bands (j+1)).length)).2
    rw [h.next] at t
    rw [← Y.property.2.2] at b t
    obtain ⟨Z,r⟩ := (b.check Y.property.1 Y.property.2.1 t).refine
      Y.property.1 Y.property.2.1
    exact ⟨⟨Z,r.child,r.contains,by rw [r.periods,Y.property.2.2,h.next]⟩,r⟩
  choose f hf using e
  obtain ⟨Y,k,t,r⟩ := h.start
  let seq : ∀ j, S j := Nat.rec (motive := S) ⟨Y,k,t,r⟩ f
  exact ⟨fun j ↦ (seq j).val,fun j ↦ (seq j).property.1,fun j ↦ (seq j).property.2.1,
    fun j ↦ (seq j).property.2.2,fun j ↦ hf j (seq j)⟩

public theorem coverage : c ∈ exceptional ∧ PrimitiveInfinite c ∧ Ample c := by
  obtain ⟨_,w⟩ := h.realize
  exact ⟨w.primitive.unbounded.infinite.exceptional_mem,w.primitive,w.ample⟩

public theorem uniform : ∃ U : ℕ → ↑components, StrictMono (period ∘ U) ∧
    ∀ j, period (U j) = q j ∧ score c (U j) ≤ 40 ∧
    dist c (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val := by
  obtain ⟨_,w⟩ := h.realize
  refine ⟨fun j ↦ (w.good j).component,w.periods,fun j ↦
    ⟨(w.good j).period_eq.trans (w.period j),(w.good j).score_bound (w.param j),?_⟩⟩
  rw [(w.good j).central_eq]
  exact (w.good j).area_bound (w.param j)

end Relative

end
end MandelbrotArea.Periods.Renorm.Landing
