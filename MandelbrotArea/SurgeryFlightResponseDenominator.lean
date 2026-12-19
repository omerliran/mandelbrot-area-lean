module

public import MandelbrotArea.SurgeryFlightResponseKernel
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Ray.Koebe.Koebe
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
# Control of normalized poles away from the postcritical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightResponse

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet Prefix Punctures
open Ramified.Landing.FullPull Ramified.Landing.FullPull.Gap
open FlightPressure
open Pushforward (invDyn poles)
open scoped Classical

variable {D V₀ : Set ℂ} {F G H : ℂ → ℂ} {u p : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ} {b₁ : ℕ → ℂ}
variable {K d η μ ν ρ θ X T : ℝ}
variable {a₀ a₁ : ℂ}

public lemma denominator (p : u ≠ 0) (q : x ≠ 0) (t : 1 ≤ R) (l : ‖z‖ ≤ R)
    (d : 1/R ≤ dist (x/u) z) :
    1-u*z/x ≠ 0 ∧ 1 ≤ (1+R^2)*‖1-u*z/x‖ := by
  have r := one_pos.trans_le t
  have g := (div_le_iff₀ r).mp d
  have a := norm_pos_iff.mpr (div_ne_zero q p)
  have f : (x/u)*(1-u*z/x) = x/u-z := by field_simp
  have e : ‖x/u‖*‖1-u*z/x‖ = dist (x/u) z := by rw [← norm_mul,f,dist_eq_norm]
  have s : ‖x/u‖ ≤ dist (x/u) z + R := by
    have m := dist_triangle (x/u) z 0
    rw [dist_zero_right,dist_zero_right] at m
    linarith only [m,l]
  have m : 1 ≤ (1+R^2)*‖1-u*z/x‖ := by
    apply le_of_mul_le_mul_left _ a
    linarith only [e,s,mul_le_mul_of_nonneg_right g r.le,
      congrArg (fun t ↦ t*R^2) e]
  refine ⟨?_,m⟩
  intro v
  rw [v,norm_zero,mul_zero] at m
  exact zero_lt_one.not_ge m

public lemma kernel_bound (w : 1-z ≠ 0) (d : 1 ≤ (1+R^2)*‖1-z‖)
    (l : ‖z‖ ≤ A*R) (t : 0 ≤ R) (e : 0 ≤ A)
    (p : ‖a₀‖ ≤ X) (q : ‖a₁‖ ≤ X) (N : ℕ) :
    ‖kernel (a₀+(N+1:ℂ)*a₁) a₁ z‖ ≤
      ((N+2:ℝ)*(1+R^2)+A*R*(1+R^2)^2)*X := by
  have x := (norm_nonneg _).trans p
  have v := norm_pos_iff.mpr w
  have u : ‖a₀+(N+1:ℂ)*a₁‖ ≤ (N+2:ℝ)*X := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖(N:ℂ)+1‖ = (N:ℝ)+1 by norm_cast]
    linarith only [p,mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (N:ℝ)+1)]
  have y : 1/‖1-z‖ ≤ 1+R^2 := (div_le_iff₀ v).mpr d
  unfold kernel
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_div,norm_pow,norm_mul,div_eq_mul_one_div,div_eq_mul_one_div _ (_^2),
    show 1/‖1-z‖^2 = (1/‖1-z‖)^2 by rw [div_pow,one_pow]]
  linarith only [mul_le_mul u y (by positivity) (by positivity),
    mul_le_mul (mul_le_mul q l (norm_nonneg _) x)
      (pow_le_pow_left₀ (by positivity) y 2) (by positivity) (by positivity)]

end FlightResponse

end
end MandelbrotArea.Periods.Surgery
