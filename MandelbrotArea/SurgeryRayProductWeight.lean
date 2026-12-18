module

public import MandelbrotArea.SurgeryRayProductLocal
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
# Transfer of the inner weight to the actual index through which the center is nearest
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace RayProduct

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T : ℝ}


@[expose] public def loadAt (c : ℂ) (H : ↑components) (n : ℕ) (L : ℝ) :=
  total c n (dist c (central H).val) (neighborhood c H L)

public lemma transfer (q : period G ≤ n) (H : ↑components) :
    times n H * times (4*period H) G ≤ 8*times n G := by
  have y := Approach.period_upper (4*period H) G
  rw [Nat.cast_mul,Nat.cast_ofNat] at y
  apply le_of_mul_le_mul_right _ (show 0 < (period G:ℝ) by exact_mod_cast period_pos G)
  linarith only [mul_le_mul_of_nonneg_left y (times_nonneg n H),
    Approach.period_upper n H,Approach.period_lower q]

public lemma weight_le (k : 10^34 ≤ times n H) (c : ℂ) (L : ℝ) :
    times n H * weight c H L ≤ 8*loadAt c H n L := by
  rw [weight,loadAt,total,total,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G h
  have e := (Circuit.mem_near.mp h).1.trans (period_bound k).1
  rw [Crowd.charge,Crowd.charge,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (transfer e H)
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))

public theorem square_contact (s : c ∉ attracting) (h : Cluster.Nearest c n H)
    (k : 10^34 ≤ times n H) (p : 1 ≤ B)
    (a : 1 ≤ L) (l : Real.log (times n H) ≤ L)
    (b : base (4*period H) ≤ L * times n H)
    (j : loadAt c H n L ≤ B * (times n H)^2) :
    dist c (central H).val * jac H ≤ constant (8*B) * times n H := by
  refine contact s h k (by linarith only [p]) a l b ?_
  apply le_of_mul_le_mul_left _ (one_pos.trans_le (times_one h.1))
  linarith only [j,weight_le k c L]

public lemma count_le (h : Cluster.Nearest c n H) (k : 10^34 ≤ times n H) (L : ℝ) :
    loadAt c H n L ≤ ∑ G ∈ neighborhood c H L, times n G := by
  apply Finset.sum_le_sum
  intro G m
  have j := h.2 G ((Circuit.mem_near.mp m).1.trans (period_bound k).1)
  have w : dist c (central H).val / dist c (central G).val ≤ 1 := by
    rcases dist_nonneg (x:=c) (y:=(central G).val) |>.eq_or_lt with v|v
    · rw [← v,div_zero]
      exact zero_le_one
    exact (div_le_one v).mpr j
  apply mul_le_of_le_one_right (times_nonneg n G)
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith only [w])

end RayProduct

end
end MandelbrotArea.Periods.Surgery
