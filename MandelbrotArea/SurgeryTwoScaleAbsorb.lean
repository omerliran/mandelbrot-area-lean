module

public import MandelbrotArea.SurgeryTwoScaleCompare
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
# Absorbing the logarithm in the width of the remaining annulus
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


public lemma absorb (p : 0 < B) (q : 0 < d)
    (w : 2*d ≤ B*(1+Real.log d)) : d ≤ B*Real.log B := by
  have k := Real.log_le_sub_one_of_pos (show 0 < d/B by positivity)
  rw [Real.log_div q.ne' p.ne'] at k
  have v : 1+Real.log d-Real.log B ≤ d/B := by linarith only [k]
  linarith only [w,(le_div_iff₀ p).mp v]

namespace Path
variable (P₀ : Path c n H R T)
include P₀

public theorem raw (p : 0 < B) (w : T^3 * burden c n 1 R ≤ B*(times n H)^2) :
    2*dist c (central H).val / reach n H ≤
      4*10^62*B*Real.log (4*10^62*B) := by
  have r := P₀.positive
  have d := center_dist_pos P₀.outside H
  have t := Edge.pos H
  have j := P₀.pos
  have a := one_pos.trans_le (times_one P₀.nearest.1)
  apply absorb (by positivity) (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ r]
  have f := Real.log_le_log (show 0 < R/reach n H by positivity)
    (div_le_div_of_nonneg_right P₀.small r.le)
  have v : 0 ≤ 1 + Real.log (R/reach n H) := add_nonneg zero_le_one P₀.log_nonneg
  have g := mul_le_mul_of_nonneg_left f (mul_nonneg p.le
    (mul_nonneg (sq_nonneg (times n H)) t.le))
  have y := P₀.bound
  rw [toll] at y
  apply le_of_mul_le_mul_left _ a
  conv_rhs =>
    rhs
    rhs
    rw [reach]
  linarith only [y,g,mul_le_mul_of_nonneg_right w (mul_nonneg v t.le)]

public theorem estimate (p : 0 < B) (w : T^3 * burden c n 1 R ≤ B*(times n H)^2) :
    dist c (central H).val * jac H ≤ 2*10^42*B*Real.log (4*10^62*B)*times n H := by
  have d := center_dist_pos P₀.outside H
  have r := P₀.positive
  have a := (div_le_iff₀ r).mp (P₀.raw p w)
  have v : 0 < Real.log (4*10^62*B) :=
    pos_of_mul_pos_right ((by positivity : 0 < 2*dist c (central H).val/reach n H).trans_le
      (P₀.raw p w)) (by positivity)
  rw [reach] at a
  have k := times_nonneg n H
  have b := mul_le_mul_of_nonneg_right a (jac_pos H).le
  have j := mul_le_mul_of_nonneg_left (Edge.scales H).2
    (show 0 ≤ B*Real.log (4*10^62*B)*times n H by positivity)
  linear_combination b/2 + 2*10^42*j

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
