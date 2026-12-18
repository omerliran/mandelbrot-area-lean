module

public import MandelbrotArea.RescaleRetreatPinch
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
# Small return derivative forces arbitrarily large image on one fixed disk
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

public lemma trap (s : c ∉ attracting) (n : ℕ)
    (h : ∀ z ∈ closedBall c (4*‖critical n c‖^2),
      dist ((quad c)^[n] z) (critical n c) ≤ ‖critical n c‖/2) : False := by
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply s
  refine mem_iUnion.mpr ⟨n+1,disk_attracts (z:=0) (show 0 < (3/2)*‖critical n c‖ by positivity)
    (by linarith only [r] : 3/2*‖critical n c‖ < 2*‖critical n c‖) ?_⟩
  intro x w
  have Y : quad c x ∈ closedBall c (4*‖critical n c‖^2) := by
    rw [mem_closedBall,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp w).le 2]
  rw [iterate_succ_apply,mem_closedBall_zero_iff]
  have P := dist_triangle ((quad c)^[n] (quad c x)) (critical n c) 0
  rw [dist_zero_right,dist_zero_right] at P
  linarith only [P,h _ Y]

/-- There is no hypothesis on parameter centers and no hypothesis of
failure of coverage. The constant 8 is independent of both B and M. -/
public theorem escape (b : 1 ≤ B) (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ‖dyn c (n+1)‖ ≤ K → ¬Crowd.Bounded c n n 8 M := by
  obtain ⟨C,t,H⟩ := core b
  obtain ⟨ε,e,F⟩ := pinch (show 0 < 1/(8*B) by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith only [b])) (2*(M+1))
  refine ⟨ε/C,by positivity,?_⟩
  intro c n s h v w
  have r := norm_pos_iff.mpr (LocalSize.no_zero s n)
  let f := fun z ↦ (quad c)^[n] z-critical n c
  have A : AnalyticOnNhd ℂ f univ := (iterate_entire c n).fun_sub analyticOnNhd_const
  apply trap s n
  intro z y
  rw [dist_eq_norm]
  apply F (by positivity) (half_pos r) A _ _ z y
  · intro x u
    rw [show 1/(8*B)*(4*‖critical n c‖^2) = ‖critical n c‖^2/(2*B) by ring] at u
    have Y := H s h x (sphere_subset_closedBall u)
    rw [dist_eq_norm] at Y
    rw [critical_step,le_div_iff₀ t] at v
    unfold f
    linarith only [Y,mul_le_mul_of_nonneg_right v r.le]
  intro x u
  rw [show 2*(4*‖critical n c‖^2) = 8*‖critical n c‖^2 by ring] at u
  apply (norm_sub_le _ _).trans
  linarith only [w _ (sphere_subset_closedBall u)]

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
