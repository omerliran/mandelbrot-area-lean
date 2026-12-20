module

public import MandelbrotArea.RimReturnPlaneMotionExterior
public import MandelbrotArea.CubicChange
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
# Logarithmic derivative bound for an exterior limit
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

open Punctures.Contacts
open Powers (model model_analytic)

/-- Carathéodory's derivative bound, including the constant boundary
case, for an exterior-valued map. -/
public lemma exterior_derivative (h : AnalyticOnNhd ℂ f (ball 0 1))
    (b : ∀ z ∈ ball (0:ℂ) 1, 1 ≤ ‖f z‖) :
    ‖deriv f 0 / f 0‖ ≤ 2*Real.log ‖f 0‖ := by
  have X := mem_ball_self (x:=(0:ℂ)) one_pos
  have A := b _ X
  rcases A.eq_or_lt with a|a
  · have C : IsLocalMin (norm ∘ f) 0 := by
      filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z g
      exact a.symm.trans_le (b _ g)
    have D : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z :=
      (isOpen_ball.eventually_mem X).mono fun z g ↦ (h z g).differentiableAt
    have E : f =ᶠ[𝓝 0] fun _ ↦ f 0 :=
      (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm D C).resolve_right
        (norm_pos_iff.mp (one_pos.trans_eq a))
    rw [E.deriv_eq,deriv_const,zero_div,norm_zero,← a,Real.log_one,mul_zero]
  have Y := Visits.logarithmic_change one_pos one_pos h
    (fun z g ↦ by rw [one_mul]; exact b _ g) (by rwa [one_mul])
  rw [one_mul,one_mul] at Y
  rwa [norm_div,div_le_iff₀ (one_pos.trans a)]

public lemma model_derivative (s : InfiniteReturns c) (k i j : ℕ) :
    deriv (modelRatio c k i j) 0 / modelRatio c k i j 0 =
      (proximity c k:ℂ) * (Prefix.rate c j - Prefix.rate c i) := by
  have h : HasDerivAt (atScale c k) (proximity c k:ℂ) 0 := by
    have h := ((hasDerivAt_id' (0:ℂ)).const_mul (proximity c k:ℂ)).const_add c
    rw [mul_one] at h
    exact h
  have u : atScale c k 0 = c := by simp [atScale]
  have P (i : ℕ) : model i c ≠ 0 :=
    mul_ne_zero (no_short_of_out s.exceptional_mem.2 i).nonzero (s.no_center _)
  have e : model i (atScale c k 0) ≠ 0 := u.symm ▸ P i
  have v := ((model_analytic j _).differentiableAt.hasDerivAt.comp 0 h).div
    ((model_analytic i _).differentiableAt.hasDerivAt.comp 0 h) e
  have E : deriv (modelRatio c k i j) 0 =
      (deriv (model j) (atScale c k 0)*(proximity c k:ℂ)*model i (atScale c k 0) -
        model j (atScale c k 0)*(deriv (model i) (atScale c k 0)*(proximity c k:ℂ))) /
        (model i (atScale c k 0))^2 := v.deriv
  rw [E,modelRatio,u,Prefix.rate,Prefix.rate]
  have p := P i
  have q := P j
  field_simp

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
