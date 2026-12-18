module

public import MandelbrotArea.SurgeryDepthRecovery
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
# Two-sided variation of the logarithm on a small concentric disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Depth

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture


public lemma compare_real (p : 0 ≤ s) (v : s ≤ 1/4) (j : r ≤ B)
    (a : (1-s)*(B-r) ≤ (1+s)*(B-t)) (b : (1-2*s)*(B-t) ≤ (1+2*s)*(B-r)) :
    |t-r| ≤ 8*s*(B-r) := by
  rw [abs_le]
  have y := sub_nonneg.mpr j
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < 1-2*s by linarith only [v])
    linarith only [b,mul_nonneg (mul_nonneg p y)
      (show 0 ≤ 1-4*s by linarith only [v])]
  apply le_of_mul_le_mul_left _ (show 0 < 1+s by positivity)
  linarith only [a,mul_nonneg p y,mul_nonneg (sq_nonneg s) y]

public theorem harnack (p : 0 < R) (v : 0 ≤ s) (j : s ≤ 1/4)
    (a : AnalyticOnNhd ℂ f (ball x R)) (d : ∀ z ∈ ball x R, f z ≠ 0)
    (t : ∀ z ∈ ball x R, ‖f z‖ < A) (l : dist y x ≤ s*R) :
    |Real.log ‖f y‖ - Real.log ‖f x‖| ≤ 8*s*(Real.log A-Real.log ‖f x‖) := by
  have u := mem_ball_self (x:=x) p
  have b : ball y (R/2) ⊆ ball x R := ball_subset_ball' (by
    linarith only [p,l,mul_le_mul_of_nonneg_right j p.le])
  have h : dist x y ≤ 2*s*(R/2) := by rw [dist_comm]; linarith only [l]
  exact compare_real v j (Real.log_le_log (norm_pos_iff.mpr (d x u)) (t x u).le)
    (Terminal.harnack p v (by linarith only [j]) a d t (mem_closedBall.mpr l))
    (Terminal.harnack (half_pos p) (by positivity : 0 ≤ 2*s) (by linarith only [j])
      (a.mono b) (fun z k ↦ d z (b k)) (fun z k ↦ t z (b k)) (mem_closedBall.mpr h))

end Depth

end
end MandelbrotArea.Periods.Surgery
