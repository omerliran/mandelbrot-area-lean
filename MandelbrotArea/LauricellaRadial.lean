module

public import MandelbrotArea.LauricellaAreas
public import MandelbrotArea.LauricellaExpression
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Finite formulas for all positive moments and a convergent series for the unweighted sum
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Periods MeasureTheory

public theorem component_expression (U : ↑components) :
    ∃ E : Formula, E.eval = (volume.real U.val:ℂ) := finite_formula (component U)

public theorem period_expression (q : ℕ) : ∃ E : Formula, E.eval = (area q:ℂ) :=
  finite_formula (period_area q)

public theorem moment_expression {n : ℕ} (p : 0 < n) :
    ∃ E : Formula, E.eval = ∑' w : {z : ℂ | ‖z‖ = 1}, w.val^n * scaledRadial w :=
  finite_formula (positive_moment p)

/-- An exact convergent series of finite expressions. This still has one term
for every period. -/
public theorem unweighted :
    ∃ E : ℕ → Formula, (∀ q, (E q).eval = (area q:ℂ)) ∧
      HasSum (fun q ↦ -2 * (E q).eval) (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) := by
  choose E h using period_expression
  refine ⟨E,h,?_⟩
  have y : HasSum area (volume.real attracting) := by
    rw [attracting,← Grid.sum_area,period_sum.tsum_eq]
    exact period_sum
  have e := Periods.moment_zero
  simp only [moment,pow_zero,one_mul] at e
  simp_rw [e,h]
  exact (Complex.hasSum_ofReal.mpr y).mul_left _

end
end MandelbrotArea.Lauricella
