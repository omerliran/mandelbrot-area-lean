module

public import MandelbrotArea.SurgeryTwoScaleShift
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
# Transferring the bound to the endpoint at a fixed number of center radii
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

public theorem center :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
      Real.exp (10^28*T^2*toll c n H R) := by
  have p := P₀.positive
  have q := one_pos.trans_le P₀.large
  have b := P₀.toll_pos
  obtain ⟨y,v,e,w⟩ := P₀.endpoint
  have k : 4*T*(10^26*T*toll c n H R+4*toll c n H R)*reach n H ≤
      10^27*T^2*toll c n H R * dist c (central H).val := by
    linarith only [mul_le_mul_of_nonneg_left P₀.distance
      (show 0 ≤ T^2*toll c n H R by positivity),mul_le_mul_of_nonneg_right P₀.large
      (show 0 ≤ T*toll c n H R*reach n H by positivity),
      show 0 ≤ T^2*toll c n H R*reach n H by positivity]
  refine (P₀.shift p v e (by positivity) w (by positivity) k).trans
    ((mul_le_mul_of_nonneg_left w (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [le_mul_of_one_le_left b.le (one_le_pow₀ P₀.large (n:=2)),b]

public theorem transfer (v : Prefix.Test c n H x)
    (e : B*dist c (central H).val = 10^29*T^3*toll c n H R*offset H) :
    ‖Crowd.outside c n (complete n H) R (central H).val‖ ≤
      Real.exp B * ‖Crowd.outside c n (complete n H) R x‖ := by
  have a := offset_pos H
  have q := one_pos.trans_le P₀.large
  have b := P₀.toll_pos
  have j : 0 ≤ B := nonneg_of_mul_nonneg_left (e.ge.trans' (by positivity))
    (center_dist_pos P₀.outside H)
  by_cases w : ‖Crowd.outside c n (complete n H) R x‖ ≤
      Real.exp (10^28*T^2*toll c n H R)
  · refine P₀.shift a v.radial v.step (by positivity) w j ?_
    linarith only [e,mul_le_mul_of_nonneg_right P₀.large
      (show 0 ≤ T^2*toll c n H R*offset H by positivity),
      show 0 ≤ T^3*toll c n H R*offset H by positivity]
  exact (P₀.center.trans (not_le.mp w).le).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp j))

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
