module

public import MandelbrotArea.SurgeryPressureDisk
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
# Contact if the pressure near the chosen center dominates the annular count
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Pressure

open Visits
open scoped Classical
open Crowd Circuit
open Expansion
open Prefix (complete complete_le burden)
open RayProduct
open Parabola hiding offset

variable {I J : Finset (↑components)}
variable {H G : ↑components} {D d α β T u h₀ : ℝ}

open TwoScale (toll)


namespace Test
variable (U₀ : Test c n H R T t x)
include U₀

public lemma strength_nonneg : 0 ≤ strength c n H R t := by
  refine Finset.sum_nonneg ?_
  intro G h
  have y := U₀.path.nearest.2 G (Circuit.mem_near.mp (Finset.mem_of_mem_erase h)).1
  exact mul_nonneg (times_nonneg _ _)
    (div_nonneg (kernel_nonneg U₀.positive y) (by norm_num))

public lemma dominant (p : 0 < B)
    (w : T^3*burden c n 1 R*t ≤ B*reach n H*(strength c n H R t + times n H)) :
    dist c (central H).val ≤ 10^30*B*reach n H *
      (1 + Real.log (2*dist c (central H).val / reach n H)) := by
  have u := U₀.path
  have s := u.positive
  have h := u.pos
  have a := one_pos.trans_le (times_one u.nearest.1)
  have b := add_pos_of_nonneg_of_pos U₀.strength_nonneg a
  have q := Real.log_le_log (show 0 < R/reach n H by positivity)
    (div_le_div_of_nonneg_right u.small s.le)
  have v := mul_le_mul_of_nonneg_left q (mul_nonneg (mul_nonneg p.le s.le) b.le)
  have y := U₀.estimate
  rw [toll] at y
  apply le_of_mul_le_mul_left _ b
  linarith only [y,v,mul_le_mul_of_nonneg_right w (add_nonneg zero_le_one u.log_nonneg)]

public theorem contact (p : 1 ≤ B)
    (w : T^3*burden c n 1 R*t ≤ B*reach n H*(strength c n H R t + times n H)) :
    dist c (central H).val*jac H ≤ 2*10^10*B*Real.log (4*10^30*B)*times n H := by
  have r := U₀.path.positive
  have d := U₀.distance
  have a := one_pos.trans_le p
  have y : 2*dist c (central H).val/reach n H ≤ 4*10^30*B*Real.log (4*10^30*B) := by
    apply TwoScale.absorb (by positivity) (by positivity)
    rw [← mul_div_assoc,div_le_iff₀ r]
    linarith only [U₀.dominant a w]
  have v := Real.log_pos (show 1 < 4*10^30*B by linarith only [p])
  rw [div_le_iff₀ r,reach] at y
  have k := times_nonneg n H
  have f := mul_le_mul_of_nonneg_right y (jac_pos H).le
  have j := mul_le_mul_of_nonneg_left (Edge.scales H).2
    (show 0 ≤ B*Real.log (4*10^30*B)*times n H by positivity)
  linear_combination f/2 + 2*10^10*j

end Test

end Pressure

end
end MandelbrotArea.Periods.Surgery
