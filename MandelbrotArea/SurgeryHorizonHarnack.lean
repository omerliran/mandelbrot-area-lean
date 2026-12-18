module

public import MandelbrotArea.SurgeryHorizonIterate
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
# Comparison of a full-cycle spatial derivative with a nearby nonattracting parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

public lemma cubic_log (s : c ∉ attracting) (m : ℕ) :
    -Real.log ‖dyn c m‖ ≤ 3*Real.log (m+1) := by
  have h := no_short_of_out s m
  have u := Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr h.nonzero)) h.inverse
  rw [Real.log_inv,Real.log_pow] at u
  norm_num at u
  exact u

public lemma cap (b : 1 ≤ B) :
    13728*(3*B^2)^3 < 10^6*B^6 := by
  have p := one_pos.trans_le b
  linarith only [pow_pos p 6]

public theorem compare (a : Anchor x y n m B) (v : 0 < m) (b : 1 ≤ B)
    (p : 0 < R) (s : Schottky.clear x R (n+m+1))
    (u : c ∉ attracting) (q : dist c x ≤ R/200000000) :
    -Real.log ‖dyn x m‖ ≤ 9*Real.log (m+1) + 12*(9+Real.log B) := by
  have j : c ∈ closedBall x ((1/2)*safe R) := mem_closedBall.mpr (by
    unfold safe; linarith only [q])
  have e (z) (w : z ∈ ball x (safe R)) : dyn z m ≠ 0 :=
    dyn_before_return (fun i l ↦ s z (safe_sub p w) i (by omega))
  have t := Terminal.harnack (safe_pos p) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (fun z _ ↦ dyn_analytic z m) e
    (fun _ h ↦ (uniform a v b p s h).trans_lt (cap b)) j
  have h := one_pos.trans_le b
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  norm_num at t
  linarith only [t,cubic_log u m,Real.log_le_sub_one_of_pos (show 0 < (10:ℝ) by norm_num)]

end Horizon

end
end MandelbrotArea.Periods.Surgery
