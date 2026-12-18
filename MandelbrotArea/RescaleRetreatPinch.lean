module

public import MandelbrotArea.RescaleRetreatFamilies
public import MandelbrotArea.SurgeryOneBranchAnnulus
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
# Small inner oscillation propagates to an intermediate circle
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

/-- At any prescribed ratio, convert an outer bound and a sufficiently
small inner bound to a prescribed tolerance on the middle disk. -/
public theorem pinch (p : 0 < η) (q : η < 1) (M : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c : ℂ} {d r : ℝ} {f : ℂ → ℂ}, 0 < d → 0 < r →
      AnalyticOnNhd ℂ f univ → (∀ z ∈ sphere c (η*d), ‖f z‖ ≤ ε*r) →
      (∀ z ∈ sphere c (2*d), ‖f z‖ ≤ M*r) →
      ∀ z ∈ closedBall c d, ‖f z‖ ≤ r := by
  obtain ⟨k,e⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  refine ⟨η^k,by positivity,?_⟩
  intro c d r f o t a i u z h
  have F : Differentiable ℂ f := fun x ↦ (a x (mem_univ _)).differentiableAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball F.diffContOnCl _
    (by rw [closure_ball c o.ne']; exact h : z ∈ closure (ball c d))
  intro w m
  have v := mem_sphere.mp (frontier_ball_subset_sphere m)
  have H := Surgery.OneBranch.annulus (B:=r/d^k) (mul_pos p o)
    (mul_lt_of_lt_one_left o q) (by linarith only [o] : d < 2*d) v
    (a.mono (subset_univ _)) k (fun x g ↦ (i _ g).trans_eq (by rw [mul_pow];field_simp))
    (fun x g ↦ (u _ g).trans ((mul_le_mul_of_nonneg_right e.le t.le).trans_eq
      (by rw [mul_pow];field_simp)))
  rwa [div_mul_cancel₀ _ (pow_ne_zero _ o.ne')] at H

public theorem core (b : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → Shielded c n B →
      ∀ z ∈ closedBall c (‖critical n c‖^2/(2*B)),
        dist ((quad c)^[n] z) (critical n c) ≤ C*‖critical n c‖^2*‖dyn c n‖ := by
  have p := one_pos.trans_le b
  have v : 1/(2*B) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [b])
  obtain ⟨C,o,H⟩ := reached b le_rfl (by positivity) v
  refine ⟨C,o,?_⟩
  intro c n s h z m
  have R := sq_pos_of_pos (norm_pos_iff.mpr (LocalSize.no_zero s n))
  apply H s h rfl _ (Envelope.subset _ m)
  refine ⟨mem_closedBall_self (by positivity),(convex_closedBall _ _).isPreconnected,?_⟩
  intro x w
  refine ⟨(mem_closedBall.mp w).trans ?_,?_⟩
  · rw [one_mul]
    exact div_le_self R.le (by linarith only [b])
  rintro y ⟨i,l,e⟩
  have D := h i l.le y e
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  have J := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (mem_closedBall.mp w)
  linarith only [D,J,mul_le_mul_of_nonneg_left (dist_triangle_left y c x) p.le,
    congrArg (B*·) (dist_comm y x),congrArg (B*·) (dist_comm c x)]

end Retreat

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
