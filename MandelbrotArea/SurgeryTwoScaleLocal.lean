module

public import MandelbrotArea.SurgeryTwoScaleBudget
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
# A bound on all local reciprocal factors at the inner endpoint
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

public lemma one_piece (h : G ∈ Circuit.near c n R)
    (v : dist c y = dist c (central H).val-reach n H) :
    1 ≤ Real.exp (times n G * Real.log (R/reach n H)) *
      ‖Cluster.piece c (complete n H) G y‖ := by
  obtain ⟨j,k⟩ := Circuit.mem_near.mp h
  have p := P₀.pos
  have q := P₀.positive
  have l := center_dist_pos P₀.outside G
  have a : reach n H ≤ dist y (central G).val := by
    linarith only [v,P₀.nearest.2 G j,dist_triangle c y (central G).val]
  have b : 1 ≤ R/reach n H * (dist y (central G).val / dist c (central G).val) := by
    rw [div_mul_div_comm,one_le_div (by positivity)]
    linarith only [mul_le_mul a k l.le dist_nonneg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (times_mono (complete_le n H) G) P₀.log_nonneg))
      (norm_nonneg _))
  rw [Cluster.piece_norm,times,Real.exp_nat_mul,Real.exp_log (by positivity),← mul_pow]
  exact one_le_pow₀ b

public theorem local_bound (v : dist c y = dist c (central H).val-reach n H) :
    1 ≤ Real.exp (toll c n H R) *
      ‖Cluster.block c (complete n H) (Circuit.near c n R) y‖ := by
  have a : Strip.weight c n R * Real.log (R/reach n H) ≤ toll c n H R := by
    rw [toll]
    linarith only [mul_le_mul_of_nonneg_right (count_le c n R) P₀.log_nonneg,
      Shell.burden_one c n R le_rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr a) (norm_nonneg _))
  rw [Cluster.block,norm_prod,Strip.weight,Finset.sum_mul,Real.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.one_le_prod₀ fun G h ↦ P₀.one_piece h v

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
