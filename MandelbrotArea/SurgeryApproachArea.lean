module

public import MandelbrotArea.SurgeryApproachTransfer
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
# Area-sensitive Koebe control at an off-center contact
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

@[expose] public def density (c : ℂ) (G : ↑components) :=
  (dist c (central G).val)^2 * π / volume.real G.val

public lemma density_nonneg (c : ℂ) (G : ↑components) : 0 ≤ density c G := by
  unfold density
  positivity

public lemma density_le :
    density c G ≤ K ↔
      (dist c (central G).val)^2 * π ≤ K * volume.real G.val :=
  div_le_iff₀ (component_area_pos _)

public lemma interior_cost (G : ↑components) (v : ‖y‖ < 1) (b : η ≤ 1)
    (k : (1-η) * dist c (central G).val ≤ dist (Dirichlet.g G y) (central G).val) :
    (1-‖y‖)^2 * Real.exp (2*(1-η)^2*density c G) ≤ 1 := by
  have p := sub_pos.mpr v
  have d := Dirichlet.point_budget G p (z:=y) (by linarith only)
  have e := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr b) dist_nonneg) k 2) Real.pi_pos.le).trans d
  have h : (1-η)^2*density c G ≤ -Real.log (1-‖y‖) := by
    rw [density,← mul_div_assoc,div_le_iff₀ (component_area_pos G)]
    exact (by ring : _ = ((1-η) * dist c (central G).val)^2 * π).trans_le
      (e.trans_eq (mul_comm _ _))
  rw [← Real.log_le_log_iff (by positivity) one_pos,Real.log_one,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp]
  norm_num
  linarith only [h]

/-- The multiplier depth and the center-to-area ratio cost the
same radial access, even if the two endpoints are at different scales. -/
public theorem area (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (b : η ≤ 1) (k : dist (Dirichlet.g G z) c ≤ η * dist c (central G).val) :
    (1-‖z‖)^2 * (η * dist c (central G).val) *
      Real.exp (2*(1-η)^2*density c G) ≤ 4 * dist (Dirichlet.g G z) c := by
  obtain ⟨y,l,h,q⟩ := transfer s G v b k
  have w := interior_cost G l b h
  linarith only [mul_le_mul_of_nonneg_right q (Real.exp_pos
    (2*(1-η)^2*density c G)).le,
    mul_le_mul_of_nonneg_right w (dist_nonneg (x:=Dirichlet.g G z) (y:=c))]

public theorem half (s : c ∉ attracting) (G : ↑components) (v : ‖z‖ < 1)
    (k : 2*dist (Dirichlet.g G z) c ≤ dist c (central G).val) :
    (1-‖z‖)^2 * dist c (central G).val * Real.exp (density c G / 2)
      ≤ 8 * dist (Dirichlet.g G z) c := by
  have w := area s G v (by norm_num : (1:ℝ)/2 ≤ 1) (by linarith only [k])
  rw [show 2*(1-(1:ℝ)/2)^2*density c G = density c G/2 by ring] at w
  linarith only [w]

end Approach

end
end MandelbrotArea.Periods.Surgery
