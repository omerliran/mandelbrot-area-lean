module

public import MandelbrotArea.SurgeryApproachArea
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# Direct parameter charts from a relative multiplier-depth test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

public lemma radial_jac (G : ↑components) (v : ‖y‖ < 1) :
    (1-‖y‖)^2 * dist (Dirichlet.g G y) (central G).val * jac G ≤ 1 := by
  have u := Univalent.growth (univalent G).ana (univalent G).inj v
  rw [show Dirichlet.g G 0 = (central G).val from (inverseBranch _).center,
    ← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr v)),mul_comm] at u
  have m : jac G * ‖deriv (Dirichlet.g G) 0‖ = 1 := by
    have a := congrArg norm (inverseBranch (central G)).derivative
    rw [norm_mul,norm_one] at a
    rw [show jac G = ‖centerDerivative (central G).val (Periods.index (central G))‖ from by
      rw [Periods.index,central_spec]; rfl]
    exact a
  apply (mul_le_mul_of_nonneg_right u (jac_pos G).le).trans
  rw [mul_comm _ (jac G),← mul_assoc,m,one_mul]
  exact v.le

public theorem jacobian (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (k : 2*dist (Dirichlet.g G z) c ≤ dist c (central G).val) :
    (1-‖z‖)^2 * dist c (central G).val * (dist c (central G).val * jac G)
      ≤ 16*dist (Dirichlet.g G z) c := by
  obtain ⟨y,l,h,q⟩ := transfer s G v (by norm_num : (1:ℝ)/2 ≤ 1) (by linarith only [k])
  have w := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg (1-‖y‖))) (jac_pos G).le
  have b := w.trans (radial_jac G l)
  linarith only [mul_le_mul_of_nonneg_right q (mul_nonneg
    (center_dist_pos s G).le (jac_pos G).le),
    mul_le_mul_of_nonneg_right b (dist_nonneg (x:=Dirichlet.g G z) (y:=c))]

public theorem contact (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (k : 2*dist (Dirichlet.g G z) c ≤ dist c (central G).val)
    (h : dist (Dirichlet.g G z) c ≤ A * ((1-‖z‖)^2 * dist c (central G).val)) :
    dist c (central G).val * jac G ≤ 16*A := by
  apply le_of_mul_le_mul_left _ (mul_pos (sq_pos_of_pos (sub_pos.mpr v)) (center_dist_pos s G))
  linarith only [jacobian s G v k,h]

public theorem chart (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (k : 2*dist (Dirichlet.g G z) c ≤ dist c (central G).val)
    (a : 0 < A)
    (h : dist (Dirichlet.g G z) c ≤ A * ((1-‖z‖)^2 * dist c (central G).val)) :
    Distortion.Chart c G (1/(64*A)) (16*π) := by
  rw [show 64*A=4*(16*A) by ring]
  exact chart_at_center s (by positivity) (contact s G v k h)

end Approach

end
end MandelbrotArea.Periods.Surgery
