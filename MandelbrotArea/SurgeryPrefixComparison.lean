module

public import MandelbrotArea.SurgeryPrefixProduct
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
# Growth from a nearest center evaluated at its protected interior point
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


namespace Data
variable (u₀ : Data c n H C R T A)
include u₀

public lemma endpoint (v : Test c n H x) :
    ‖dyn x (complete n H)‖ = (offset H/dist c (central H).val)^(n/period H) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) x‖ *
        ‖Crowd.outside c n (complete n H) R x‖ := by
  rw [Crowd.split u₀.outside (complete_le _ _) R,norm_mul,Cluster.block,
    ← Finset.mul_prod_erase _ _ u₀.mem,norm_mul,Cluster.piece_norm,v.step,complete,
    Nat.mul_div_cancel _ (period_pos H)]
  rfl

public lemma initial :
    (offset H*jac H)^(n/period H) = (offset H/dist c (central H).val)^(n/period H) *
      ‖Cluster.block c (complete n H) ((Circuit.near c n R).erase H) (central H).val‖ *
        ‖Crowd.outside c n (complete n H) R (central H).val‖ := by
  rw [mul_assoc,← factor u₀.outside u₀.mem,← mul_pow,← mul_assoc,
    div_mul_cancel₀ _ (center_dist_pos u₀.outside H).ne']

public lemma sum_cost (h : B*dist c (central H).val =
    40*T^2*Strip.budget c n R C T A*offset H) :
    24*offset H/dist c (central H).val * Strip.mass c n R + B ≤
      cost c n C R T A * offset H / dist c (central H).val := by
  have p := center_dist_pos u₀.outside H
  have t := offset_pos H
  have y : Strip.mass c n R ≤ T^2*Strip.budget c n R C T A := by
    refine le_trans ?_ (le_mul_of_one_le_left (zero_le_one.trans u₀.one) (one_le_pow₀ u₀.scale))
    linarith only [Real.log_nonneg u₀.large,u₀.base]
  rw [le_div_iff₀ p,add_mul,mul_right_comm (_ / _),div_mul_cancel₀ _ p.ne',cost]
  linarith only [h,mul_le_mul_of_nonneg_right y t.le]

public theorem compare (v : Test c n H x) :
    (offset H*jac H)^(n/period H) ≤
      Real.exp (cost c n C R T A * offset H / dist c (central H).val) * 10^34 := by
  have p := center_dist_pos u₀.outside H
  let B := 40*T^2*Strip.budget c n R C T A*offset H / dist c (central H).val
  have a : B*dist c (central H).val = 40*T^2*Strip.budget c n R C T A*offset H :=
    div_mul_cancel₀ _ p.ne'
  have t := offset_pos H
  have y := u₀.product v
  have q := u₀.shift (offset_pos H) v.radial v.step a
  refine le_trans ?_ (mul_le_mul (Real.exp_le_exp.mpr (u₀.sum_cost a)) v.bound
    (norm_nonneg _) (by positivity))
  rw [u₀.initial,u₀.endpoint v,Real.exp_add]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left y (by positivity)) q
    (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

end Data

end Prefix

end
end MandelbrotArea.Periods.Surgery
