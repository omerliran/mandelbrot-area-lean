module

public import MandelbrotArea.SurgeryTwoScaleCap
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
# The two-scale derivative comparison without a record hypothesis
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

public lemma sum_cost (h : B*dist c (central H).val =
    10^29*T^3*toll c n H R*offset H) :
    24*offset H/dist c (central H).val * Strip.mass c n R + B ≤
      10^30*T^3*toll c n H R * offset H / dist c (central H).val := by
  have p := center_dist_pos P₀.outside H
  have t := offset_pos H
  have b := P₀.toll_pos
  rw [le_div_iff₀ p,add_mul,mul_right_comm (_ / _),div_mul_cancel₀ _ p.ne']
  linarith only [h,mul_le_mul_of_nonneg_right P₀.mass_le t.le,
    le_mul_of_one_le_left (mul_nonneg b.le t.le) (one_le_pow₀ P₀.large (n:=3)),mul_pos b t]

public theorem compare (v : Prefix.Test c n H x) :
    (offset H*jac H)^(n/period H) ≤
      Real.exp (10^30*T^3*toll c n H R * offset H / dist c (central H).val) * 10^34 := by
  obtain ⟨C,u₀⟩ := P₀.prefix_data
  have p := center_dist_pos u₀.outside H
  let B := 10^29*T^3*toll c n H R*offset H / dist c (central H).val
  have a : B*dist c (central H).val = 10^29*T^3*toll c n H R*offset H :=
    div_mul_cancel₀ _ p.ne'
  have t := offset_pos H
  have y := u₀.product v
  have q := P₀.transfer v a
  refine le_trans ?_ (mul_le_mul (Real.exp_le_exp.mpr (P₀.sum_cost a)) v.bound
    (norm_nonneg _) (by positivity))
  rw [u₀.initial,u₀.endpoint v,Real.exp_add]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left y (by positivity)) q
    (norm_nonneg _) (by positivity)) ?_
  exact le_of_eq (by ring)

public theorem bound :
    times n H * dist c (central H).val ≤ 10^42*T^3*toll c n H R*Edge.radius H := by
  obtain ⟨x,v⟩ := Prefix.nearest P₀.outside P₀.nearest P₀.old
  have r : 10^11 ≤ offset H*jac H := by
    rw [offset]
    linarith only [(Edge.scales H).1]
  have y := Prefix.growth (by
    change 4 ≤ times n H
    linarith only [P₀.old]) ((pow_le_pow_left₀ (by norm_num) r (n/period H)).trans
      (P₀.compare v))
  have b := (le_div_iff₀ (center_dist_pos P₀.outside H)).mp y
  rw [offset] at b
  unfold times
  linarith only [b]

end Path

end TwoScale

end
end MandelbrotArea.Periods.Surgery
