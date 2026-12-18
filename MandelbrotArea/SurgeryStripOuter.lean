module

public import MandelbrotArea.SurgeryStripReverse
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
# Comparison of exterior factors on a disk with no auxiliary enlargement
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


namespace Local
variable (u₀ : Local c n R A)
include u₀

public theorem exterior (a : 1 ≤ L) (b : 1 ≤ C) (v : R ≤ L*(R-r))
    (h : dist c y < r) (j : i ≤ n) (m : Low c C n)
    (k : 2*(1+Real.log (price c n R L A*C))*dist c y ≤ B*(r-dist c y)) :
    ‖Circuit.outer c n i R y‖ ≤ C * Real.exp (2*B) := by
  have p := dist_nonneg.trans_lt h
  have q := price_pos c n R L A
  have f := u₀.large_price a b
  have j₀ := dist_nonneg (x:=c) (y:=y)
  have l := one_pos.trans_le b
  have g : 0 ≤ B := nonneg_of_mul_nonneg_left
    ((mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (Real.log_pos f).le))
      j₀).trans k) (sub_pos.mpr h)
  have x : y ∈ ball c r := mem_ball.mpr (by rwa [dist_comm])
  have w : ‖Crowd.outside c n n R y‖ ≤ Real.exp B * ‖dyn c n‖ := by
    have e := Cluster.shift p q f (fun z _ ↦ outside_analytic c n n R z)
      (fun _ hy ↦ u₀.minimum a le_rfl v hy)
      (by rw [outside_base u₀.outside]; exact m.bounded) x (by linarith only [k,j₀] :
        2*Real.log (price c n R L A*C)*dist c y ≤ B*(r-dist c y))
    rwa [outside_base u₀.outside] at e
  have t : ‖dyn c n‖ ≤ C * (Real.exp B * ‖Crowd.outside c n i R y‖) := by
    by_cases Y : ‖Crowd.outside c n i R y‖ ≤ C
    · have e := reverse p q (fun z _ ↦ outside_analytic c n i R z)
        (fun _ hy ↦ u₀.minimum a j v hy) Y h k
      rw [outside_base u₀.outside] at e
      exact (m _ j).trans (mul_le_mul_of_nonneg_left e l.le)
    exact m.bounded.trans (le_mul_of_one_le_right l.le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_exp g) (b.trans (not_le.mp Y).le)))
  rw [outside_ratio j,norm_mul] at w
  apply le_of_mul_le_mul_right _ (pos_of_mul_pos_right
    (one_pos.trans_le (u₀.minimum a j v x)) q.le)
  rw [two_mul,Real.exp_add]
  exact (w.trans (mul_le_mul_of_nonneg_left t (Real.exp_pos _).le)).trans_eq (by ring)

end Local

end Strip

end
end MandelbrotArea.Periods.Surgery
