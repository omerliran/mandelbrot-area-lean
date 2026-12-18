module

public import MandelbrotArea.SurgeryTwoScaleEndpoint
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
# Moving the exterior product to the center from either inward point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace TwoScale

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}


namespace Path
variable (P₀ : Path c n H R T)
include P₀

public lemma log_cost (L : ℝ) :
    Real.log (Strip.price c n R (2*T) (Strip.weight c n R) * Real.exp L) ≤
      10^26*T*toll c n H R + L := by
  rw [Real.log_mul (Strip.price_pos _ _ _ _ _).ne' (Real.exp_pos _).ne',Real.log_exp]
  exact add_le_add_left P₀.log_bound _

public theorem shift (p : 0 < t) (v : dist c x = dist c (central H).val - t)
    (e : dist x (central H).val = t) (a : 0 ≤ L)
    (b : ‖Crowd.outside c n (complete n H) R x‖ ≤ Real.exp L)
    (j : 0 ≤ B)
    (h : 4*T*(10^26*T*toll c n H R+L)*t ≤ B*dist c (central H).val) :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
      Real.exp B * ‖Crowd.outside c n (complete n H) R x‖ := by
  let d := dist c (central H).val
  let r := (R+d)/2
  let β := (R-d)/2+t
  have l : d < R := P₀.closer
  have m : t < β := by unfold β; linarith only [l]
  have V : ball x β ⊆ ball c r := by
    intro z k
    rw [mem_ball,dist_comm]
    have s := mem_ball.mp k
    rw [dist_comm] at s
    change dist c x = d-t at v
    unfold β at s
    unfold r
    linarith only [s,v,dist_triangle c x z]
  have y : 1 ≤ 2*T := by linarith only [P₀.large]
  have w : R ≤ 2*T*(R-r) := by unfold r d; linarith only [P₀.margin]
  refine Cluster.shift (p.trans m) (Strip.price_pos c n R (2*T) (Strip.weight c n R))
    (P₀.support.large_price y (Real.one_le_exp a))
    (fun z _ ↦ outside_analytic _ _ _ _ _) (fun z k ↦ P₀.support.minimum y
      (complete_le _ _) w (V k)) b (by rwa [mem_ball,dist_comm,e]) ?_
  rw [e,show β-t = (R-d)/2 by unfold β; ring]
  have q := one_pos.trans_le P₀.large
  have u := mul_le_mul_of_nonneg_left (P₀.closer.le.trans P₀.margin) j
  apply le_of_mul_le_mul_left _ q
  unfold d
  linarith only [u,h,mul_le_mul_of_nonneg_right (P₀.log_cost L) (mul_nonneg q.le p.le)]

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
