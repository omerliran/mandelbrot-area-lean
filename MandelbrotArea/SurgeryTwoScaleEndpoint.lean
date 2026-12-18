module

public import MandelbrotArea.SurgeryTwoScaleLocal
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A dynamic cap for the exterior factor at the longer displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TwoScale

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Path
variable (P₀ : Path c n H R T)
include P₀

public lemma polynomial : 64*(times n H)^2 ≤ Real.exp (3*toll c n H R) := by
  have u := P₀.age_le.trans P₀.burden_le
  have t : 64 ≤ Real.exp (toll c n H R) := by
    linarith only [P₀.old,u,Real.add_one_le_exp (toll c n H R)]
  have p : times n H ≤ Real.exp (toll c n H R) := by
    linarith only [u,Real.add_one_le_exp (toll c n H R)]
  rw [show 3*toll c n H R = toll c n H R + (toll c n H R+toll c n H R) by ring,
    Real.exp_add,Real.exp_add,← sq]
  exact mul_le_mul t (pow_le_pow_left₀ (times_nonneg _ _) p 2) (sq_nonneg _)
    (Real.exp_pos _).le

public theorem endpoint :
    ∃ y, dist c y = dist c (central H).val-reach n H ∧
      dist y (central H).val = reach n H ∧
      ‖Crowd.outside c n (complete n H) R y‖ ≤ Real.exp (4*toll c n H R) := by
  obtain ⟨y,v,e,w⟩ := P₀.point
  refine ⟨y,v,e,?_⟩
  have k := w.trans P₀.polynomial
  rw [Crowd.split P₀.outside (complete_le _ _) R,norm_mul] at k
  have g := mul_le_mul_of_nonneg_left k (Real.exp_pos (toll c n H R)).le
  rw [← Real.exp_add,show toll c n H R + 3*toll c n H R = 4*toll c n H R by ring,
    ← mul_assoc] at g
  exact (le_mul_of_one_le_left (norm_nonneg _) (P₀.local_bound v)).trans g

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
