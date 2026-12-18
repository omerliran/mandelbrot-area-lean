module

public import MandelbrotArea.SurgeryTwoScaleCoverage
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
# The signed radial gain of every center in a supporting disk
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

@[expose] public def gain (c : ℂ) (H G : ↑components) (t : ℝ) :=
  t * (t + (dist c (central G).val - dist c (central H).val))

@[expose] public def kernel (c : ℂ) (H G : ↑components) (t : ℝ) :=
  gain c H G t / ((dist (central H).val (central G).val)^2 + gain c H G t)

public lemma gain_lb (p : 0 < t) (v : dist c (central H).val ≤ dist c (central G).val) :
    t^2 ≤ gain c H G t := by
  rw [gain]
  linarith only [mul_le_mul_of_nonneg_left v p.le]

public lemma kernel_nonneg (p : 0 < t) (v : dist c (central H).val ≤ dist c (central G).val) :
    0 ≤ kernel c H G t := by
  have g := (sq_pos_of_pos p).trans_le (gain_lb p v)
  rw [kernel]
  positivity

public lemma kernel_lb (p : 0 < t) (v : dist c (central H).val ≤ dist c (central G).val)
    (u : dist (central H).val (central G).val ≤ t) :
    1/2 ≤ kernel c H G t := by
  have g := (sq_pos_of_pos p).trans_le (gain_lb p v)
  rw [kernel,le_div_iff₀ (by positivity)]
  linarith only [(pow_le_pow_left₀ dist_nonneg u 2).trans (gain_lb p v)]

public lemma kernel_exp (p : 0 < t) (v : dist c (central H).val ≤ dist c (central G).val) :
    Real.exp (kernel c H G t) * (dist (central H).val (central G).val)^2 ≤
      (dist (central H).val (central G).val)^2 + gain c H G t := by
  have g := (sq_pos_of_pos p).trans_le (gain_lb p v)
  have w : 0 < (dist (central H).val (central G).val)^2 + gain c H G t := by positivity
  rw [← le_inv_mul_iff₀ (Real.exp_pos _),← Real.exp_neg]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) w.le)
  rw [kernel,add_mul,neg_mul,div_mul_cancel₀ _ w.ne']
  linarith only

end Pressure

end
end MandelbrotArea.Periods.Surgery
