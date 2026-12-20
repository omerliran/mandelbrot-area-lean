module

public import MandelbrotArea.RimReturnPlaneSeparatorLog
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
# A family of disjoint obstacle coordinates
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}


open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}

/-- Disjoint obstacle coordinates V and the displacement g of
the two marked points. At the meeting g vanishes. The constant
zero coordinate represents infinity. -/
public structure Traces (c a : ℂ) (R A : ℝ) (g : ℂ → ℂ) (𝒱 : Set (ℂ → ℂ)) : Prop where
  scale : 1 ≤ A
  pos : 0 < R
  hol : AnalyticOnNhd ℂ g (ball c R)
  upper : ∀ z ∈ ball c R, ‖g z‖ ≤ A
  lower : 1 ≤ ‖g c‖*A
  meet : g a = 0
  zero : (fun _ ↦ (0:ℂ)) ∈ 𝒱
  ana : ∀ V ∈ 𝒱, AnalyticOnNhd ℂ V (ball c R)
  bound : ∀ V ∈ 𝒱, ∀ z ∈ ball c R, ‖V z‖ ≤ A
  avoids : ∀ V ∈ 𝒱, ∀ z ∈ ball c R, 1+g z*V z ≠ 0
  apart : ∀ V ∈ 𝒱, ∀ W ∈ 𝒱, EqOn V W (ball c R) ∨ ∀ z ∈ ball c R, V z ≠ W z

/-- Uniform comparison of the moving ratios at every obstacle,
including the constant coordinate. -/
public theorem traces_close (p : 0 ≤ β) (q : β < 1) (u : 1 ≤ A) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c a : ℂ} {R : ℝ} {g : ℂ → ℂ} {𝒱},
      Traces c a R A g 𝒱 → ∀ V ∈ 𝒱, ∀ W ∈ 𝒱,
      dist (1+g c*V c) (1+g c*W c) < d →
      ∀ z ∈ closedBall c (β*R), dist (1+g z*V z) (1+g z*W z) < ε := by
  have P := one_pos.trans_le u
  obtain ⟨σ,t,H⟩ := Terminal.small_value p q (div_pos e P) (2*A+1)
  refine ⟨σ/A,div_pos t P,?_⟩
  intro c a R g 𝒱 T V j W k D z m
  have x : z ∈ ball c R := closedBall_subset_ball (mul_lt_of_lt_one_left T.pos q) m
  have b : ‖V z - W z‖ < ε/A := by
    rcases T.apart V j W k with f|f
    · rw [f x,sub_self,norm_zero]
      exact div_pos e P
    apply H T.pos ((T.ana _ j).sub (T.ana _ k)) (fun y l ↦ sub_ne_zero.mpr (f _ l)) _ _ m
    · intro y l
      exact (norm_sub_le _ _).trans_lt
        (by linarith only [T.bound _ j _ l,T.bound _ k _ l])
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul,lt_div_iff₀ P] at D
    change ‖V c-W c‖ < σ
    linarith only [D,mul_le_mul_of_nonneg_right T.lower (norm_nonneg (V c-W c))]
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right (T.upper z x) (norm_nonneg _)).trans_lt
    ((lt_div_iff₀' P).mp b)

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
