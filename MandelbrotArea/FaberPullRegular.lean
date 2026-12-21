module

public import MandelbrotArea.FaberPullWeight
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A summability condition at almost every landing parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


/-- A sufficient condition on one critical orbit, independent of the angle used to find it. -/
public structure Regular (c : ℂ) : Prop where
  mem : c ∈ M
  free : ∀ j, critical j c ≠ 0
  sum : Summable (weight c)

public theorem typical : ∀ᵐ θ ∂volume.restrict angles, Regular (land θ) := by
  filter_upwards [membership,safe_land,collet_eckmann,polynomial_recurrence] with θ e f l y
  exact ⟨e,safe_critical f,weight_sum l y⟩

public lemma Regular.ne (a : Regular c) (j : ℕ) : dyn c j ≠ 0 := by
  induction j with
  | zero => simp [dyn,Periods.orbit]
  | succ j ih =>
    rw [Periods.dyn_succ]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (a.free j)) ih

public lemma Regular.pos (a : Regular c) (j : ℕ) : 0 < cost c j := by
  have h := norm_pos_iff.mpr (inv_ne_zero (a.ne j))
  unfold cost
  positivity

public lemma Regular.weight_pos (a : Regular c) (j : ℕ) : 0 < weight c j :=
  mul_pos (a.pos j) (pow_pos (inv_pos.mpr (norm_pos_iff.mpr (a.free j))) _)

public lemma Regular.cost_eq (a : Regular c) (j : ℕ) :
    cost c j = ‖critical j c‖^2 * weight c j := by
  have h := norm_pos_iff.mpr (a.free j)
  rw [weight]
  field_simp

public lemma Regular.cost_le (a : Regular c) (j : ℕ) :
    cost c j ≤ 4 * weight c j := by
  rw [a.cost_eq j]
  have b : ‖critical j c‖^2 ≤ 4 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using
      pow_le_pow_left₀ (norm_nonneg _) (critical_bound a.mem j) 2
  exact mul_le_mul_of_nonneg_right b (weight_nonneg _ _)

public lemma Regular.cost_sum (a : Regular c) : Summable (cost c) :=
  Summable.of_nonneg_of_le (cost_nonneg _) a.cost_le (a.sum.mul_left _)

@[expose] public def total (c : ℂ) := ∑' j, weight c j

public lemma Regular.le_total (a : Regular c) (j : ℕ) : weight c j ≤ total c :=
  a.sum.le_tsum _ (fun _ _ ↦ weight_nonneg _ _)

public lemma Regular.total_pos (a : Regular c) : 0 < total c :=
  (a.weight_pos 0).trans_le (a.le_total 0)
end
end MandelbrotArea.Faber.Pull
