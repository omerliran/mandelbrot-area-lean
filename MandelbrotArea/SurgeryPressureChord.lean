module

public import MandelbrotArea.SurgeryPressureKernel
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
# A uniform logarithmic gain from the exact chord formula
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


public lemma chord_lower (p : 0 < t) (q : 2*t ≤ dist c (central H).val)
    (u : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c)
    (v : dist c (central H).val ≤ dist c (central G).val) :
    (dist (central H).val (central G).val)^2 + gain c H G t ≤
      Real.exp (2*t/dist c (central H).val) *
        (dist (Cone.along H z t) (central G).val)^2 := by
  let d := dist c (central H).val
  let s := dist (central H).val (central G).val
  let b := dist (Cone.along H z t) (central G).val
  have a : 0 < d := by unfold d; linarith only [p,q]
  have l : d*(s^2+gain c H G t) ≤ d*b^2 + t*s^2 := by
    have h := RayProduct.chord H (central G).val d t u
    rw [show Cone.along H z d = c from e] at h
    unfold s gain b d at *
    linarith only [h,mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right v (dist_nonneg (x:=c) (y:=(central G).val))) p.le]
  have y : s^2 ≤ 2*b^2 := by
    have j := (sq_pos_of_pos p).trans_le (gain_lb p v)
    apply le_of_mul_le_mul_left _ a
    change 2*t ≤ d at q
    linarith only [l,mul_le_mul_of_nonneg_right q (sq_nonneg s),mul_pos a j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (sq_nonneg b))
  change s^2+gain c H G t ≤ (2*t/d+1)*b^2
  rw [add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ a]
  linarith only [l,mul_le_mul_of_nonneg_left y p.le]

public theorem chord (p : 0 < t) (q : 2*t ≤ dist c (central H).val)
    (u : ‖z‖ = 1) (e : Cone.along H z (dist c (central H).val) = c)
    (v : dist c (central H).val ≤ dist c (central G).val) :
    Real.exp (kernel c H G t/2)*dist (central H).val (central G).val ≤
      Real.exp (t/dist c (central H).val)*dist (Cone.along H z t) (central G).val := by
  have y := (kernel_exp p v).trans (chord_lower p q u e v)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq (Real.exp _),sq (Real.exp _),← Real.exp_add,← Real.exp_add,
    add_halves,← add_div,← two_mul]
  exact y

end Pressure

end
end MandelbrotArea.Periods.Surgery
