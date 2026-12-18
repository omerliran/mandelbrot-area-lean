module

public import MandelbrotArea.RescaleGrowingSpan
public import MandelbrotArea.ReturnClock
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A logarithmically growing interval of controlled center distances
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

open Ramified.Landing.FullPull.Gap

public lemma root_floor (s : c ∈ exceptional) (e : z ∈ zeros c m) :
    1 < (16*(6:ℝ)^m)^2 * dist z c := by
  obtain ⟨j,u,v⟩ := e
  obtain ⟨x,rfl⟩ := MandelbrotArea.Periods.Ramified.root c z
  have h : 1/(16*6^m) < ‖x‖ := by
    by_contra! l
    have d : (1:ℝ)/(16*6^m) ≤ 1/(16*6^j) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) u) (by norm_num))
    apply s.2 (mem_iUnion.mpr ⟨j+1,?_⟩)
    apply Folds.capture_pair s.1 x (l.trans d)
    rw [iterate_succ_apply,v,norm_zero]
    positivity
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow,← mul_pow]
  exact one_lt_pow₀ ((div_lt_iff₀' (by positivity)).mp h) (by decide)

public theorem logarithmic (v : 0 < δ) (b : 1 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n m : ℕ}, c ∈ exceptional → Shielded c n B →
      (∃ y ∈ zeros c n, (16*(6:ℝ)^m)^2 * (C*dist y c) ≤ 1) →
      proximity c n < (1+δ) * proximity c (n+1+m) := by
  obtain ⟨C,t,u⟩ := before v b
  refine ⟨C,t,?_⟩
  rintro c n m s h ⟨y,a,k⟩
  have w (z) (v : z ∈ zeros c m) : C * dist y c < dist z c :=
    lt_of_mul_lt_mul_left (k.trans_lt (root_floor s v)) (sq_nonneg _)
  have j : m ≤ n := by
    by_contra! e
    obtain ⟨i,l,p⟩ := a
    exact (w y ⟨i,l.trans e.le,p⟩).not_ge (le_mul_of_one_le_left dist_nonneg t)
  exact u s.2 h j ⟨y,a,w⟩

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
