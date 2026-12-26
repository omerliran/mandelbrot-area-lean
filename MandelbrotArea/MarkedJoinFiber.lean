module

public import MandelbrotArea.MarkedJoinBasic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Finite fibers and circles avoiding them
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {r : ℝ}

/-- Each additional inverse step introduces at most two signs. -/
public theorem pushed_finite (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (z : ℂ) :
    ((P ∘ quad x)^[j] ⁻¹' {z}).Finite := by
  induction j generalizing z with
  | zero => exact finite_singleton z
  | succ j ih =>
    rcases ((P ∘ quad x)^[j+1] ⁻¹' {z}).eq_empty_or_nonempty with e | ⟨w, hw⟩
    · rw [e]
      exact finite_empty
    let v := (P ∘ quad x)^[j] w
    refine ((ih v).union (ih (-v))).subset ?_
    intro y hy
    have eq : (P ∘ quad x)^[j+1] y = (P ∘ quad x)^[j+1] w :=
      (mem_singleton_iff.mp hy).trans (mem_singleton_iff.mp hw).symm
    rw [iterate_succ_apply', iterate_succ_apply', comp_apply, comp_apply] at eq
    have sq : ((P ∘ quad x)^[j] y)^2 = v^2 := add_right_cancel (P.injective eq)
    exact sq_eq_sq_iff_eq_or_eq_neg.mp sq

/-- A sufficiently small circle can be chosen to miss the whole inverse fiber. -/
public theorem fiber_sphere (x : ℂ) (P : ℂ ≃ₜ ℂ) (j : ℕ) (z a : ℂ) (s : 0 < r) :
    ∃ l : ℝ, 0 < l ∧ l < r ∧ z ∉ (P ∘ quad x)^[j] '' sphere a l := by
  obtain ⟨l, ⟨p, q⟩, avoid⟩ := (Ioo_infinite s).exists_notMem_finite
    ((pushed_finite x P j z).image (fun y ↦ dist y a))
  refine ⟨l, p, q, ?_⟩
  rintro ⟨y, hy, e⟩
  exact avoid ⟨y, e, mem_sphere.mp hy⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
