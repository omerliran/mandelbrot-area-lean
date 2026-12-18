module

public import MandelbrotArea.SurgeryShieldRead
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
# A polynomial bound in one minus log depth
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Shield

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


@[expose] public def budget (τ : ℝ) := 10^36*(1-Real.log τ)^3

public lemma cap_log (a : 0 < τ) (b : τ ≤ 1) :
    1+Real.log (cap (factor τ)) ≤ 1000*(1-Real.log τ) := by
  have j := one_pos.trans_le (factor_large a b)
  rw [cap,Real.log_mul (by norm_num) (pow_pos j _).ne',Real.log_pow,
    show (10000000000:ℝ) = 10^10 by norm_num,Real.log_pow,factor,
    Real.log_pow,Real.log_div (by norm_num) a.ne']
  push_cast
  linarith only [Real.log_nonpos a.le b,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 32)]

public lemma price_bound (b : 1 ≤ B) :
    price (6*B^2) (4*loss B) ≤ 10^26*(1+Real.log (cap B))^3 := by
  have p := one_pos.trans_le b
  have j := Real.log_nonneg (cap_large b)
  have r := Real.log_le_log (by positivity : 0 < 3*(6*B^2)^2)
    (show 3*(6*B^2)^2 ≤ cap B by
      rw [cap]
      linarith only [pow_pos p 4])
  have d := mul_le_mul_of_nonneg_left (show Real.log (3*(6*B^2)^2)+12 ≤
      12*(1+Real.log (cap B)) by linarith only [r,j])
    (by positivity : 0 ≤ 1056*(3*(4*loss B)^2))
  apply d.trans
  rw [loss]
  linarith only [pow_pos (show 0 < 1+Real.log (cap B) by positivity) 3]

public lemma bound (a : 0 < τ) (b : τ ≤ 1) :
    price (6*factor τ^2) (4*loss (factor τ)) < budget τ := by
  have j := Real.log_nonpos a.le b
  have k := factor_large a b
  have h := Real.log_nonneg (cap_large k)
  have v := pow_le_pow_left₀ (by positivity) (cap_log a b) 3
  apply (price_bound k).trans_lt
  rw [budget]
  linarith only [v,pow_pos (show 0 < 1-Real.log τ by linarith only [j]) 3]

public lemma log_bound (a : 0 < τ) (b : τ ≤ 1) :
    Real.log (budget τ) ≤ 324+3*Real.log (1-Real.log τ) := by
  have l : 0 < 1-Real.log τ := by linarith only [Real.log_nonpos a.le b]
  rw [budget,Real.log_mul (by norm_num) (pow_pos l _).ne',Real.log_pow,Real.log_pow]
  push_cast
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 10 by norm_num)]

end Shield

end
end MandelbrotArea.Periods.Surgery
