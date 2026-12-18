module

public import MandelbrotArea.SurgeryPrefixTest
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
# Cost of the local factors for a tested inward displacement
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Prefix

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open RayProduct

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma increment (p : 0 < d) (q : d ≤ 2*D) (w : d ≤ R) (l : 0 < t) :
    1+8*t/D ≤ Real.exp (24*t/d * Real.log (1+R/D)) := by
  have h : 0 < D := by linarith only [p,q]
  have f := (div_le_iff₀ h).mpr q
  have j : d/D ≤ 3*Real.log (1+d/D) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_lower (by positivity)) (by norm_num))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ d/D)]
  have k := j.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (add_le_add_right (div_le_div_of_nonneg_right w h.le) _)) (by norm_num))
  have y := mul_le_mul_of_nonneg_left k (by positivity : 0 ≤ 8*t/d)
  rw [show 8*t/d*(d/D) = 8*t/D by field_simp] at y
  refine le_trans ?_ (Real.add_one_le_exp _)
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y]

namespace Data
variable (u₀ : Data c n H C R T A)
include u₀

public lemma single (v : Test c n H x) (h : period G ≤ n) :
    ‖Cluster.piece c (complete n H) G (central H).val‖ ≤
      Real.exp (24*offset H/dist c (central H).val * Crowd.charge c n R G) *
        ‖Cluster.piece c (complete n H) G x‖ := by
  have p := center_dist_pos u₀.outside H
  have r := offset_pos H
  have i := increment p (v.near G h) u₀.closer.le r
  have k := (v.comparison G h).trans (mul_le_mul_of_nonneg_right i dist_nonneg)
  have w : Crowd.charge c (complete n H) R G ≤ Crowd.charge c n R G := by
    have a := u₀.support.pos
    exact mul_le_mul_of_nonneg_right (times_mono (complete_le _ _) G)
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ 24*offset H/dist c (central H).val)))
    (norm_nonneg _))
  rw [Cluster.piece_norm,Cluster.piece_norm,Crowd.charge,times,mul_left_comm,Real.exp_nat_mul,
    ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right k dist_nonneg

public lemma product (v : Test c n H x) :
    ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ ≤
      Real.exp (24*offset H/dist c (central H).val * Strip.mass c n R) *
        ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) x‖ := by
  have b : total c n R ((Circuit.near c n R).erase H) ≤ Strip.mass c n R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun V _ _ ↦ charge_nonneg _ _ u₀.support.pos.le V)
  have p := center_dist_pos u₀.outside H
  have r := offset_pos H
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 24*offset H/dist c (central H).val)))
    (norm_nonneg _))
  rw [Cluster.block,Cluster.block,norm_prod,norm_prod,total,Finset.mul_sum,Real.exp_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun G a ↦ u₀.single v (Circuit.mem_near.mp (Finset.mem_of_mem_erase a)).1)

end Data

end Prefix

end
end MandelbrotArea.Periods.Surgery
