module

public import MandelbrotArea.SurgeryCrowdGeometry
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
# A uniform lower bound after removing precisely the local zeros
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

@[expose] public def fee (n : ℕ) (L B : ℝ) := Real.exp (65*L*B) * ((n:ℝ)+1)^3

namespace Geometry

variable (u : Geometry c n d L B)
include u

public lemma minimum (s : c ∉ attracting) (j : i ≤ n)
    (a : ∀ z, AnalyticAt ℂ g z)
    (e : ∀ z, dyn z i = Cluster.block c i (near c n (2*(L*d))) z * g z)
    (h : x ∈ ball c (L*d)) :
    1 ≤ fee n L B * ‖g x‖ := by
  let I := near c n (2*(L*d))
  have y := tendsto_nhdsWithin_of_tendsto_nhds (s:={x}ᶜ)
    ((a x).continuousAt.norm.tendsto.const_mul (fee n L B))
  apply ge_of_tendsto y
  filter_upwards [block_near s I i x,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h)]
    with z q k
  have v := u.raw s j (mem_ball.mp k).le
  rw [e,norm_mul] at v
  have t : ((i:ℝ)+1)^3 ≤ ((n:ℝ)+1)^3 := pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast Nat.add_le_add_right j 1) _
  have f := v.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right t (by positivity)) (by positivity))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr q)
  unfold fee I
  linarith only [f]

public lemma fee_large (a : 1 ≤ C) : 1 < fee n L B * C := by
  have b := one_pos.trans_le u.large
  have t : 0 < L := lt_of_lt_of_le (by norm_num) u.wide
  exact one_lt_mul_of_lt_of_le
    (one_lt_mul_of_lt_of_le (Real.one_lt_exp_iff.mpr (by positivity))
      (one_le_pow₀ (by simp))) a

public lemma estimate (a : 1 ≤ C) (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B) :
    2 * Real.log (fee n L B * C) ≤ 264*B*(L-2) := by
  have k := one_pos.trans_le a
  rw [fee,mul_assoc,Real.log_mul (by positivity) (by positivity),Real.log_exp]
  linarith only [z,mul_le_mul_of_nonneg_right u.wide (zero_le_one.trans u.large)]

public lemma change (s : c ∉ attracting) (j : i ≤ n) (a : 1 ≤ C)
    (z : Real.log (((n:ℝ)+1)^3*C) ≤ L*B)
    (h : ∀ z, AnalyticAt ℂ g z)
    (e : ∀ z, dyn z i = Cluster.block c i (near c n (2*(L*d))) z * g z)
    (w : dist x c ≤ d) (k : dist x y = d) (t : ‖g x‖ ≤ C) :
    ‖g y‖ ≤ Real.exp (264*B) * ‖g x‖ := by
  have p := u.positive
  have l : d < L*d-d := by linarith only [p,mul_le_mul_of_nonneg_right u.wide p.le]
  have m : ball x (L*d-d) ⊆ ball c (L*d) := by
    intro v b
    rw [mem_ball]
    linarith only [mem_ball.mp b,w,dist_triangle v x c]
  refine Cluster.shift (p.trans l) (show 0 < fee n L B by unfold fee; positivity)
    (u.fee_large a) (fun v _ ↦ h v) (fun v k ↦ u.minimum s j h e (m k))
    t (by rwa [mem_ball,dist_comm,k]) ?_
  rw [k]
  linarith only [mul_le_mul_of_nonneg_right (u.estimate a z) p.le]

end Geometry

end Crowd

end
end MandelbrotArea.Periods.Surgery
