module

public import MandelbrotArea.SurgeryCrowdDistance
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
# Multiplicative cancellation at a nearby attracting component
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

public lemma inside_piece (s : c ∉ attracting) (j : i ≤ n) (p : 0 ≤ d)
    (a : 1 ≤ L) (v : dist (Dirichlet.g G z) c ≤ L*d) :
    ‖Cluster.piece c i G (Dirichlet.g G z)‖ ≤
      Real.exp (L * charge c n d G) * (16*‖z‖)^(i/period G) := by
  have u := zero_le_one.trans a
  by_cases h : ‖z‖ ≤ 1/2
  · rw [piece_norm]
    apply le_trans _ (le_mul_of_one_le_left (by positivity)
      (Real.one_le_exp (mul_nonneg u (charge_nonneg c n p G))))
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (center_dist_pos s G)]
    exact (disk_increment s G h).trans_eq (by ring)
  apply le_trans _ (le_mul_of_one_le_right (Real.exp_pos _).le
    (one_le_pow₀ (by linarith only [h])))
  rw [piece_norm]
  exact (charge_power s v (Nat.div_le_div_right j)).trans
    (Real.exp_le_exp.mpr (charge_scale c n p a G))

public lemma block_inside (s : c ∉ attracting) (j : i ≤ n) (p : 0 < d)
    (a : 1 ≤ L) (v : dist (Dirichlet.g G z) c ≤ L*d) (w : G ∈ I)
    (t : dist c (central G).val ≤ 2*(L*d)) (b : total c n d I ≤ B) :
    ‖Cluster.block c i I (Dirichlet.g G z)‖ ≤
      Real.exp (49*L*B) * ‖z‖^(i/period G) := by
  have u := zero_le_one.trans a
  have b₀ := (total_nonneg c n p.le I).trans b
  have k := (times_mono j G).trans (times_le (n:=n) s p (by rwa [mul_assoc] : dist c
    (central G).val ≤ 2*L*d))
  have e := (charge_le (n:=n) (c:=c) p.le w).trans b
  have q : times i G ≤ 3*L*B := k.trans
    (mul_le_mul (by linarith only [a]) e (charge_nonneg c n p.le G) (by positivity))
  have r : (16:ℝ)^(i/period G) ≤ Real.exp (48*L*B) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    change times i G * Real.log 16 ≤ _
    linarith only [q,mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)) (times_nonneg i G),times_nonneg i G]
  rw [Cluster.block,← Finset.mul_prod_erase I _ w,norm_mul]
  have y := mul_le_mul (inside_piece s j p.le a v) (block_bound s j p.le a v (I.erase G))
    (norm_nonneg _) (by positivity)
  apply y.trans
  rw [mul_pow,show 49*L*B = L*B + 48*L*B by ring,Real.exp_add]
  rw [total,← Finset.add_sum_erase I _ w] at b
  have k := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b u)
  rw [mul_add,Real.exp_add] at k
  have q₀ := mul_le_mul_of_nonneg_right (mul_le_mul k r (by positivity) (by positivity))
    (pow_nonneg (norm_nonneg z) (i/period G))
  unfold total
  exact (by ring : _ = _).trans_le q₀

end Crowd

end
end MandelbrotArea.Periods.Surgery
