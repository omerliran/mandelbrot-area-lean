module

public import MandelbrotArea.RescaleRetreatLinks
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# A chain of strictly earlier preimages at every shielded small derivative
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

namespace Retreat
open Ramified.Landing.FullPull.Gap ClusterPath Growth
open Contraction.Carve.Clearance
variable {C L : ℝ} {S V : Set ℂ}

@[expose] public def Wall (c : ℂ) (n k : ℕ) (B A ε : ℝ) :=
  ∃ y : ℂ, dist y c = A*‖critical n c‖^2 ∧ Linked c y n k B ε

public theorem control (b : 1 ≤ B) (a : 1 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ¬Wall c n n B A ε →
      ∀ z ∈ closedBall c (A*‖critical n c‖^2),
        dist ((quad c)^[n] z) (critical n c) ≤ C*‖critical n c‖^2*‖dyn c n‖ := by
  obtain ⟨C,t,H⟩ := offset b a q u
  refine ⟨C,t,?_⟩
  intro c n s h f z e
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  have R := sq_pos_of_pos r
  have F : Differentiable ℂ ((quad c)^[n]) := fun x ↦ (state c x n).2.differentiableAt
  rw [dist_eq_norm]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (F.sub (differentiable_const (critical n c))).diffContOnCl _
    (by rw [closure_ball c (mul_pos (one_pos.trans_le a) R).ne'];exact e :
      z ∈ closure (ball c (A*‖critical n c‖^2)))
  intro y m
  have V := mem_sphere.mp (frontier_ball_subset_sphere m)
  rw [Pi.sub_apply,← dist_eq_norm]
  exact H s h ((div_le_self R.le b).trans ((le_mul_of_one_le_left R.le a).trans V.ge))
    V.le (fun w ↦ f ⟨y,V,w⟩)

public theorem small (b : 1 ≤ B) (a : 4 ≤ A) (q : 0 < ε) (u : ε ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ‖dyn c (n+1)‖ ≤ K → Wall c n n B A ε := by
  obtain ⟨C,t,H⟩ := control b (by linarith only [a] : 1 ≤ A) q u
  refine ⟨1/C,by positivity,?_⟩
  intro c n s h v
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  by_contra f
  apply s
  refine mem_iUnion.mpr ⟨n+1,disk_attracts (z:=0) (show 0 < (3/2)*‖critical n c‖ by positivity)
    (by linarith only [r] : 3/2*‖critical n c‖ < 2*‖critical n c‖) ?_⟩
  intro x w
  have Y : quad c x ∈ closedBall c (A*‖critical n c‖^2) := by
    rw [mem_closedBall,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg ‖critical n c‖),
      pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp w).le 2]
  have J := H s h f _ Y
  rw [critical_step,le_div_iff₀ t] at v
  rw [iterate_succ_apply,mem_closedBall_zero_iff]
  have P := dist_triangle ((quad c)^[n] (quad c x)) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at P
  linarith only [P,J,mul_le_mul_of_nonneg_right v r.le]

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
