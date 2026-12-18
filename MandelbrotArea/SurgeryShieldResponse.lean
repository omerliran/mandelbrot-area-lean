module

public import MandelbrotArea.SurgeryShieldTransport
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
# A marked spatial derivative along a late critical segment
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


@[expose] public def response (i m : ℕ) (f : ℂ → ℂ) (x : ℂ) :=
  Capture.derivative x i m * (mark i x - f x) / (mark (i+m) x - f x)

public lemma derivative_analytic (i m : ℕ) :
    AnalyticOnNhd ℂ (fun x ↦ Capture.derivative x i m) (ball c R) := by
  induction m with
  | zero => exact analyticOnNhd_const
  | succ m ih =>
    have t : (fun x ↦ Capture.derivative x i (m+1)) =
        fun x ↦ 2*mark (i+m) x * Capture.derivative x i m := by
      funext x
      rw [Capture.derivative,mulAt_step,point,← forward]
      rfl
    rw [t]
    exact fun _ h ↦ (analyticAt_const.mul (analytic _ _ h)).mul (ih _ h)

public lemma derivative_ne (s : Schottky.clear c R n) (t : x ∈ ball c R)
    (p : 0 < i) (u : i+m ≤ n) :
    Capture.derivative x i m ≠ 0 := by
  apply regular
  intro j l e
  exact separated s t p (by omega : i+j ≤ n) e rfl

public lemma response_regular (s : Schottky.clear c R n) (p : 0 < i) (l : i+m+j ≤ n)
    (d : Schottky.Pull c R j f) :
    AnalyticOnNhd ℂ (response i m f) (ball c R) ∧
      ∀ x ∈ ball c R, response i m f x ≠ 0 := by
  have t (x) (h : x ∈ ball c R) :=
    sub_ne_zero.mpr (separated s h (by omega : 0 < i+m) l (d.ends _ h))
  refine ⟨fun x h ↦ ((derivative_analytic _ _ _ h).mul
    ((analytic _ _ h).sub (d.ana _ h))).div ((analytic _ _ h).sub (d.ana _ h)) (t x h),
    fun x h ↦ ?_⟩
  exact div_ne_zero (mul_ne_zero (derivative_ne s h p (by omega : i+m ≤ n))
    (sub_ne_zero.mpr (separated s h p (by omega : i+j ≤ n) (d.ends _ h)))) (t x h)

public lemma norm_response (i m : ℕ) (f : ℂ → ℂ) (x : ℂ) :
    ‖response i m f x‖ = ‖Capture.derivative x i m‖ *
      dist (mark i x) (f x) / dist (mark (i+m) x) (f x) := by
  rw [response,norm_div,norm_mul,dist_eq_norm,dist_eq_norm]

end Shield

end
end MandelbrotArea.Periods.Surgery
