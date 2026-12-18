module

public import MandelbrotArea.SurgeryStripOuter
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
# A signed center comparison valid right up to any chosen local radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Strip

open Visits
open scoped Classical
open Crowd Circuit
open Expansion

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


@[expose] public def budget (c : ℂ) (n : ℕ) (R C T A : ℝ) :=
  1 + Real.log (((n:ℝ)+1)^3*C) + mass c n R + 2*10^25*T*A

namespace Local
variable (u₀ : Local c n R A)
include u₀

omit u₀ in
public lemma log_price (b : 1 ≤ C) (T : ℝ) :
    1 + Real.log (price c n R (2*T) A*C) = budget c n R C T A := by
  have p := one_pos.trans_le b
  rw [price,budget,mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  ring

public theorem outer (a : 1 ≤ T) (b : 1 ≤ C) (h : R ≤ T*(R-dist c y))
    (j : i ≤ n) (m : Low c C n) :
    ‖Circuit.outer c n i R y‖ ≤ C * Real.exp (8*T*budget c n R C T A) := by
  have f : 1 ≤ 2*T := by linarith only [a]
  have p := u₀.pos
  have q := one_pos.trans_le a
  have l := sub_pos.mp (pos_of_mul_pos_right (p.trans_le h) q.le)
  let r := (R+dist c y)/2
  have d : dist c y < r := by unfold r; linarith only [l]
  have v : R ≤ 2*T*(R-r) := by unfold r; linarith only [h]
  have e : T*(r-dist c y) ≥ dist c y/2 := by unfold r; linarith only [h,l]
  rw [show 8*T*budget c n R C T A = 2*(4*T*budget c n R C T A) by ring]
  apply u₀.exterior f b v d j m
  have g := Real.log_pos (u₀.large_price f b)
  rw [← log_price b T]
  linarith only [mul_le_mul_of_nonneg_left e (by linarith only [g] :
    0 ≤ 1 + Real.log (price c n R (2*T) A*C))]

public theorem signed (a : 1 ≤ T) (b : 1 ≤ C) (h : R ≤ T*(R-dist c (central H).val))
    (j : period H ≤ n) (m : Low c C n) :
    times n H * Real.log (dist c (central H).val * jac H) ≤
      Real.log C + 8*T*budget c n R C T A + Layer.sum c n H (Circuit.near c n R) := by
  have p := u₀.pos
  have q := one_pos.trans_le a
  have l := sub_pos.mp (pos_of_mul_pos_right (p.trans_le h) q.le)
  have w : H ∈ Circuit.near c n R := Circuit.mem_near.mpr ⟨j,l.le⟩
  apply Real.exp_le_exp.mp
  rw [times,Real.exp_nat_mul,Real.exp_log (mul_pos (center_dist_pos u₀.outside H) (jac_pos _)),
    Circuit.local_identity u₀.outside w,Real.exp_add,Real.exp_add,Real.exp_log (one_pos.trans_le b),
    Layer.exp_sum u₀.outside,mul_comm (C * _)]
  apply mul_le_mul_of_nonneg_left (u₀.outer a b h (Nat.mod_le _ _) m)
  rw [← Layer.exp_sum u₀.outside]
  exact (Real.exp_pos _).le

end Local

end Strip

end
end MandelbrotArea.Periods.Surgery
