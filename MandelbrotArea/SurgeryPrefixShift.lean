module

public import MandelbrotArea.SurgeryPrefixCap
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
# Exterior comparison along an inward radial segment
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

public theorem shift (p : 0 < t) (v : dist c x = dist c (central H).val - t)
    (e : dist x (central H).val = t)
    (h : B*dist c (central H).val = 40*T^2*Strip.budget c n R C T A*t) :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
      Real.exp B * ‖Crowd.outside c n (complete n H) R x‖ := by
  have a₀ := u₀.positive
  have q := one_pos.trans_le u₀.one
  have a : 0 ≤ B := nonneg_of_mul_nonneg_left
    (h.ge.trans' (by positivity)) (center_dist_pos u₀.outside H)
  by_cases g : ‖Crowd.outside c n (complete n H) R x‖ ≤ cap c n C R T A
  · let d := dist c (central H).val
    let r := (R+d)/2
    let b := (R-d)/2+t
    have l : d < R := u₀.closer
    have m : t < b := by unfold b; linarith only [l]
    have V : ball x b ⊆ ball c r := by
      intro z k
      rw [mem_ball,dist_comm]
      have s := mem_ball.mp k
      rw [dist_comm] at s
      change dist c x = d-t at v
      unfold b at s
      unfold r
      linarith only [s,v,dist_triangle c x z]
    have y : 1 ≤ 2*T := by linarith only [u₀.scale]
    have j : R ≤ 2*T*(R-r) := by unfold r d; linarith only [u₀.margin]
    refine Cluster.shift (p.trans m) (Strip.price_pos c n R (2*T) A)
      (u₀.support.large_price y u₀.cap_large)
      (fun z _ ↦ outside_analytic _ _ _ _ _)
      (fun z k ↦ u₀.support.minimum y (complete_le _ _) j (V k)) g
      (by rwa [mem_ball,dist_comm,e]) ?_
    rw [e,show b-t = (R-d)/2 by unfold b; ring]
    exact u₀.lift p.le (u₀.closer.le.trans u₀.margin) h
  exact (u₀.center.trans (not_le.mp g).le).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp a))

end Data

end Prefix

end
end MandelbrotArea.Periods.Surgery
