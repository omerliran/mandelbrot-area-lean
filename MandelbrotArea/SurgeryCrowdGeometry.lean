module

public import MandelbrotArea.SurgeryCrowdInside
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
# Uniform protection from centers outside a single parameter disk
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

public structure Geometry (c : ℂ) (n : ℕ) (d L B : ℝ) : Prop where
  positive : 0 < d
  wide : 4 ≤ L
  large : 1 ≤ B
  local_sum : total c n d (near c n (2*(L*d))) ≤ B
  outer : ∀ G : ↑components, period G ≤ n →
    2*(L*d) < dist c (central G).val →
    ∀ z : ℂ, ‖z‖ < 1 → dist (Dirichlet.g G z) c ≤ L*d →
      times n G * (1-‖z‖) ≤ 2*L*B

namespace Geometry

variable (u : Geometry c n d L B)
include u

public lemma radius : 0 < L*d := mul_pos (lt_of_lt_of_le (by norm_num) u.wide) u.positive

public lemma outside (s : c ∉ attracting) (j : i ≤ n) (h : period G ≤ n)
    (m : ‖z‖ < 1) (v : dist (Dirichlet.g G z) c ≤ L*d)
    (w : G ∉ near c n (2*(L*d))) :
    1 ≤ Real.exp (64*L*B) * (((i:ℝ)+1)^3 * ‖dyn (Dirichlet.g G z) i‖) := by
  have a : 2*(L*d) < dist c (central G).val :=
    lt_of_not_ge (fun y ↦ w (mem_near.mpr ⟨h,y⟩))
  have b := u.outer G h a z m v
  exact (rim_exp j (center_half s G v a) m b).trans
    (mul_le_mul_of_nonneg_left (cubic_interior G m i) (Real.exp_pos _).le)

public lemma raw (s : c ∉ attracting) (j : i ≤ n) (v : dist x c ≤ L*d) :
    ‖Cluster.block c i (near c n (2*(L*d))) x‖ ≤
      Real.exp (65*L*B) * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by
  have a : 1 ≤ L := le_trans (by norm_num) u.wide
  have e := zero_le_one.trans a
  have f := zero_le_one.trans u.large
  have t := u.local_sum
  have g := (block_bound s j u.positive.le a v _).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t e))
  have k : 65*L*B = L*B + 64*L*B := by ring
  by_cases y : DeepPoint x i
  · obtain ⟨G,z,m,rfl,h,_⟩ := y.chart
    have l : period G ≤ n := (show period G ≤ i by
      simpa using (Nat.le_div_iff_mul_le (period_pos G)).mp h).trans j
    by_cases w : G ∈ near c n (2*(L*d))
    · apply (block_inside s j u.positive a v w (mem_near.mp w).2 t).trans
      exact mul_le_mul (Real.exp_le_exp.mpr
        (by linarith only [mul_nonneg e f])) (cubic_interior G m i)
        (by positivity) (by positivity)
    rw [k,Real.exp_add,mul_assoc]
    exact g.trans (le_mul_of_one_le_right (by positivity) (u.outside s j l m v w))
  rw [k,Real.exp_add,mul_assoc]
  have w : 1 ≤ 2 * (((i:ℝ)+1)^3 * ‖dyn x i‖) := by rw [← mul_assoc]; exact le_of_not_gt y
  have r : 2 ≤ Real.exp (64*L*B) := by
    apply le_trans _ (Real.add_one_le_exp _)
    linarith only [one_le_mul_of_one_le_of_one_le a u.large]
  exact g.trans (le_mul_of_one_le_right (by positivity)
    (w.trans (mul_le_mul_of_nonneg_right r (by positivity))))

end Geometry

end Crowd

end
end MandelbrotArea.Periods.Surgery
