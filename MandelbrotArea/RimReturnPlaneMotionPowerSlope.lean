module

public import MandelbrotArea.RimReturnPlaneMotionContract
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Power estimates for ratios of dynamical derivatives
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}

open Powers (model model_analytic)

public lemma model_clear (h : Schottky.clear c R (k+1)) (u : a ∈ ball c R)
    (l : i ≤ k) : model i a ≠ 0 := by
  have D : dyn a i ≠ 0 := by
    induction i with
    | zero => simp [dyn,orbit]
    | succ i ih =>
      rw [dyn_succ]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (h _ u _ (by omega))) (ih (by omega))
  exact mul_ne_zero D (h _ u _ (Nat.lt_succ_of_le l))

/-- The quotient of models records both the marked position ratio
and the dynamical slope. -/
public lemma model_lag (l : i ≤ j) (p : critical i a ≠ 0) :
    model j a = deriv ((quad a)^[j-i]) (critical i a) *
      relativeMap a i j 1 * model i a := by
  have H := dyn_add a i (j-i)
  rw [Nat.sub_add_cancel l] at H
  rw [model,model,H,relative_at_one l]
  field_simp

public lemma model_reverse (l : i ≤ j) (p : critical i a ≠ 0) (q : model i a ≠ 0) :
    ‖model i a / model j a‖ =
      (‖deriv ((quad a)^[j-i]) (critical i a)‖ * ‖relativeMap a i j 1‖)⁻¹ := by
  rw [model_lag l p,mul_comm _ (model i a),← div_div,div_self q,one_div,norm_inv,norm_mul]

public theorem power_slope (h : Schottky.clear c R (k+1)) (p : 0 < R)
    (l : i ≤ k) (u : j ≤ k) (n : ℕ) (m : 0 < n)
    (b : ∀ a ∈ ball c R, ‖model i a / model j a‖ ^ n ≤ 2) :
    (n:ℝ)*‖model i c / model j c‖^n*‖Prefix.rate c i-Prefix.rate c j‖ ≤ 8/R := by
  have H : AnalyticOnNhd ℂ (model i / model j) (ball c R) :=
    fun a y ↦ (model_analytic _ _).div (model_analytic _ _) (model_clear h y u)
  have E := half_derivative p (H.pow n) (M:=2) (fun a y ↦ by
    rw [Pi.pow_apply,Pi.div_apply,norm_pow]
    exact b _ y) (mem_closedBall_self (half_pos p).le)
  have v := model_clear h (mem_ball_self p) l
  have w := model_clear h (mem_ball_self p) u
  have D := (model_analytic i c).differentiableAt.hasDerivAt.div (model_analytic j c).differentiableAt.hasDerivAt w
  have C : deriv ((model i/model j)^n) c = (n:ℂ)*(model i c/model j c)^n *
      (Prefix.rate c i-Prefix.rate c j) := by
    rw [(D.pow _).deriv,Pi.div_apply,Prefix.rate,Prefix.rate]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m.ne'
    rw [Nat.succ_sub_one,pow_succ (model i c/model j c) n]
    field_simp
  rw [C,norm_mul,norm_mul,Complex.norm_natCast,norm_pow] at E
  rw [show (4:ℝ)*2 = 8 by norm_num] at E
  exact E

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
