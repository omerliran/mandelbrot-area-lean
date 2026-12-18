module

public import MandelbrotArea.RescalePowerWindow
public import MandelbrotArea.ShapeQuadratic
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
# The quadratic map seen from a deep return without specifying a nearby center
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

namespace Powers
variable {C U₀ : ℝ}

/-- The parameter in the coordinates given by the critical derivative. -/
@[expose] public def model (n : ℕ) (c : ℂ) : ℂ := dyn c n * critical n c

@[expose] public def index (n j : ℕ) := j*(n+1)+n

@[expose] public def sample (n j : ℕ) (c : ℂ) : ℂ :=
  dyn c n * critical (index n j) c

public lemma index_succ (n j : ℕ) : index n j + 1 = (j+1)*(n+1) := by
  unfold index
  rw [Nat.succ_mul,Nat.add_assoc]

public lemma index_next (n j : ℕ) : index n (j+1) = index n j + (n+1) := by
  unfold index
  rw [Nat.succ_mul]
  omega

public lemma model_analytic (n : ℕ) (c : ℂ) : AnalyticAt ℂ (model n) c :=
  (dyn_analytic c n).mul ((critical_entire n).analyticAt c)

public lemma sample_analytic (n j : ℕ) (c : ℂ) : AnalyticAt ℂ (sample n j) c :=
  (dyn_analytic c n).mul ((critical_entire (index n j)).analyticAt c)

public lemma model_size (u : ‖dyn c (n+1)‖ ≤ A) : ‖model n c‖ ≤ A := by
  rw [dyn_succ,norm_mul,norm_mul,Complex.norm_two] at u
  rw [model,norm_mul]
  linarith only [u,mul_nonneg (norm_nonneg (dyn c n)) (norm_nonneg (critical n c))]

public theorem sample_bound (j : ℕ) (p : 1 ≤ A) :
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ ∀ {c : ℂ} {n : ℕ}, critical n c ≠ 0 →
      Contacts.Deep c n B → ‖dyn c (n+1)‖ ≤ A →
      ‖critical (index n j) c‖ ≤ T*‖critical n c‖ ∧ ‖sample n j c‖ ≤ T*A := by
  obtain ⟨B,T,b,t,F⟩ := blocks (j+1) p
  refine ⟨B,T,b,t,?_⟩
  intro c n o h u
  have v := (F o h u le_rfl).1
  rw [← index_succ,critical,dist_eq_norm,add_sub_cancel_right,norm_pow] at v
  have y : ‖critical (index n j) c‖ ≤ T*‖critical n c‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg (zero_le_one.trans t) (norm_nonneg _))
    rw [mul_pow]
    exact v.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ t (by decide : 2 ≠ 0))
      (sq_nonneg _))
  refine ⟨y,?_⟩
  have m := model_size u
  rw [model,norm_mul] at m
  rw [sample,norm_mul]
  apply (mul_le_mul_of_nonneg_left y (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left m (zero_le_one.trans t)

end Powers

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
