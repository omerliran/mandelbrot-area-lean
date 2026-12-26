module

public import MandelbrotArea.DiskDepthCut
public import MandelbrotArea.DiskDepthCount
public import MandelbrotArea.DiskDepthDegree
public import MandelbrotArea.DiskDepthInside
public import MandelbrotArea.DiskDepthZero
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A single physical filtration for every iterate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}

/-- The induction keeps the whole filtration and all multiplicity
bounds at once, using one simultaneous choice at each step. -/
public theorem layered_exists (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (p : h ≤ 8*(m+1)) : ∃ D, Layered m x P ψ φ s G k h D := by
  induction h with
  | zero =>
    obtain ⟨D,l,v⟩ := initial_layer d
    refine ⟨D,l,v,?_,?_⟩
    · intro T _ j r
      obtain rfl := Nat.eq_zero_of_le_zero r
      exact v.zero_cut P T
    · intro j r
      obtain rfl := Nat.eq_zero_of_le_zero r
      exact zero_count m x P 0 D
  | succ h ih =>
    obtain ⟨D,l⟩ := ih (Nat.le_of_succ_le p)
    obtain ⟨E,a,b,u⟩ := next_layer d p (labels_subset_markSet d.cycle h) l.layer l.primary
    refine ⟨E,?_,b,?_,?_⟩
    · rw [markSet_succ]
      exact a
    · intro T e j r
      cases j with
      | zero => exact b.zero_cut P T
      | succ j =>
        have w := Nat.le_of_succ_le_succ r
        exact (l.cut T e j w).step d.cycle w e u
    · intro j r
      cases j with
      | zero => exact zero_count m x P (h+1) E
      | succ j => exact (l.count j (Nat.le_of_succ_le_succ r)).step u

/-- The two maps agree on which island is hit at each stage. -/
public theorem Layered.agreement (d : Layered m x P ψ φ s G k h D)
    (p : j ≤ h) (r : i ≤ m) (z : ℂ) :
    (quad x)^[j] z ∈ hole m x ψ φ s G k (h-j) i ↔
    (P ∘ quad x)^[j] z ∈ hole m x ψ φ s G k (h-j) i :=
  (d.cut _ (.inl rfl) j p i r z).trans (d.cut _ (.inr rfl) j p i r z).symm

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
