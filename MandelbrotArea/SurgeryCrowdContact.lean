module

public import MandelbrotArea.SurgeryCrowdOutside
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
# Parameter contact from logarithmic local influence and exterior separation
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

namespace Geometry

variable (u : Geometry c n d L B)
include u

public lemma bound (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n) (j : i ≤ n)
    (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B) (h : dist c y = d) :
    ‖Circuit.outer c n i (2*(L*d)) y‖ ≤ C * Real.exp (528*B) := by
  have v := u.upper s a l z h
  rw [outside_ratio j,norm_mul] at v
  have k := v.trans (mul_le_mul_of_nonneg_left (u.lower s a l j z h) (Real.exp_pos _).le)
  have p := u.positive
  have b : y ∈ ball c (L*d) := by
    rw [mem_ball,dist_comm,h]
    linarith only [p,mul_le_mul_of_nonneg_right u.wide p.le]
  have w := u.minimum s j (outside_analytic c n i (2*(L*d))) (split s j _) b
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right (one_pos.trans_le w)
    (by unfold fee; positivity))
  rw [show 528*B = 264*B+264*B by ring,Real.exp_add]
  exact k.trans_eq (by ring)

public theorem power (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B) (h : dist c (central H).val = d)
    (t : period H ≤ n) :
    (dist c (central H).val * jac H)^(n/period H) ≤ C * Real.exp (529*B) := by
  have p := u.positive
  have w : H ∈ near c n (2*(L*d)) :=
    mem_near.mpr ⟨t,by linarith only [h,p,mul_le_mul_of_nonneg_right u.wide p.le]⟩
  rw [local_identity s w]
  have b := influence_bound s n H (near c n (2*(L*d)))
  rw [h] at b
  have k := b.trans (Real.exp_le_exp.mpr u.local_sum)
  apply (mul_le_mul k (u.bound s a l (Nat.mod_le _ _) z h)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  rw [show 529*B = B+528*B by ring,Real.exp_add]
  ring

end Geometry

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (t : period H ≤ n) (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*(A*times n H))
    (u : Geometry c n (dist c (central H).val) L (A*times n H)) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*A) := by
  have k := Nat.div_pos t (period_pos H)
  have y := pow_le_pow_right₀ a (show 1 ≤ n/period H from k)
  rw [pow_one] at y
  have p := one_pos.trans_le a
  apply le_of_pow_le_pow_left₀ k.ne' (by positivity)
  apply (u.power s a l z rfl t).trans
  rw [mul_pow,← Real.exp_nat_mul]
  exact mul_le_mul y (by unfold times; exact le_of_eq (by congr 1; ring))
    (by positivity) (by positivity)

public theorem chart (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (t : period H ≤ n) (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*(A*times n H))
    (u : Geometry c n (dist c (central H).val) L (A*times n H)) :
    Distortion.Chart c H (1/(4*(C*Real.exp (529*A)))) (16*π) :=
  chart_at_center s (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (contact s a l t z u)

end Crowd

end
end MandelbrotArea.Periods.Surgery
