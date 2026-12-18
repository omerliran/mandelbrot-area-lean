module

public import MandelbrotArea.SurgeryCrowdCharge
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
# Logarithmic growth bounds permitting much closer competing centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Crowd

open Visits Cluster Circuit
open scoped Classical
variable {H G : ↑components} {I J : Finset (↑components)} {d t₀ : ℝ}

public lemma charge_power (s : c ∉ attracting) (h : dist x c ≤ d) (j : i ≤ n/period G) :
    (dist x (central G).val / dist c (central G).val)^i ≤ Real.exp (charge c n d G) := by
  have p := center_dist_pos s G
  have v := dist_nonneg.trans h
  rw [charge,times,Real.exp_nat_mul,Real.exp_log (by positivity)]
  have k : dist x (central G).val / dist c (central G).val ≤
      1 + d / dist c (central G).val := by
    rw [div_le_iff₀ p,add_mul,one_mul,div_mul_cancel₀ _ p.ne']
    linarith only [h,dist_triangle x c (central G).val]
  apply (pow_le_pow_left₀ (by positivity) k i).trans
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) j

public lemma influence_bound (s : c ∉ attracting) (n : ℕ) (H : ↑components)
    (I : Finset (↑components)) :
    influence c n H (I.erase H) ≤ Real.exp (total c n (dist c (central H).val) I) := by
  have y : total c n (dist c (central H).val) (I.erase H) ≤
      total c n (dist c (central H).val) I :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun V _ _ ↦ charge_nonneg c n dist_nonneg V)
  apply le_trans _ (Real.exp_le_exp.mpr y)
  rw [total,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
  intro G _
  exact charge_power s (dist_comm _ _).le (Nat.sub_le _ _)

public lemma block_bound (s : c ∉ attracting) (j : i ≤ n) (p : 0 ≤ d)
    (a : 1 ≤ L) (v : dist x c ≤ L*d) (I : Finset (↑components)) :
    ‖Cluster.block c i I x‖ ≤ Real.exp (L * total c n d I) := by
  rw [Cluster.block,norm_prod,total,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
  intro G _
  rw [piece_norm]
  exact (charge_power s v (Nat.div_le_div_right j)).trans
    (Real.exp_le_exp.mpr (charge_scale c n p a G))

public lemma times_le (s : c ∉ attracting) (u : 0 < d) (v : dist c (central G).val ≤ L*d) :
    times n G ≤ (1+L) * charge c n d G := by
  have p := center_dist_pos s G
  have l : 0 < L := pos_of_mul_pos_left (p.trans_le v) u.le
  have t : 0 < d / dist c (central G).val := by positivity
  have w : 1 ≤ L * (d / dist c (central G).val) := by
    rw [← mul_div_assoc,one_le_div p]
    exact v
  have h : 1 ≤ (1+L) * Real.log (1+d/dist c (central G).val) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (log_lower t.le) (by positivity : 0 ≤ 1+L))
    rw [← mul_div_assoc,one_le_div (by positivity)]
    linarith only [w]
  rw [charge,mul_left_comm]
  exact le_mul_of_one_le_right (times_nonneg _ _) h

end Crowd

end
end MandelbrotArea.Periods.Surgery
