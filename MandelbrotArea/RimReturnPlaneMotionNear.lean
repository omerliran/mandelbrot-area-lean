module

public import MandelbrotArea.RimReturnPlaneMotionClose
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
# Displacement of a long preimage under parameter variation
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

variable {I₀ J₁ : ι → ℕ}

/-- Closeness is uniform in the slope budget and in every fixed
number of lags. Only the eventual threshold depends on them. -/
public theorem near_pull (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (q : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (A K : ℝ), 1 ≤ A → 0 < K →
      ∀ᶠ v in l, ∀ {R : ℝ} {n : ℕ} {Z : ℂ → ℂ}, 0 < R →
      Schottky.clear c R (κ₀ v+1) → 0 < n → n ≤ κ₀ v + m*(J₁ v-I₀ v) →
      Pull c R n Z → ‖Z c‖ ≤ A*‖critical (κ₀ v) c‖ → ‖mulAt c (Z c) n‖ ≤ K →
      dist (Z c) (critical (I₀ v) c) ≤ d*‖critical (κ₀ v) c‖ →
      ∀ a ∈ closedBall c (R/4), dist (Z a / critical (I₀ v) a) 1 ≤ ε := by
  obtain ⟨D,p,H⟩ := keep_close q
  obtain ⟨U,u,G⟩ := FlightWindow.source b₀
  have J := one_pos.trans_le u
  refine ⟨D/U,div_pos p J,?_⟩
  intro m A K y z
  obtain ⟨d,r,F⟩ := level_free s f b₀ t e m y z (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  filter_upwards [w d r,(late_levels s b₀ w).eventually F] with v g P
  intro R n Z V W N L B₁ X Y T₀ a a₀
  have S : ball c (1/2*R) ⊆ ball c R := ball_subset_ball (by linarith only [V])
  have l := g.2.first.le.trans g.2.last
  have Ω := G s g.1 (norm_nonneg _)
  have h := Ω.earlier _ l
  have E := P g.1 g.2 V W N L B₁ X Y
  apply H (by positivity : 0 < (1:ℝ)/2*R) N
    (show Pull c (1/2*R) n Z from ⟨B₁.ana.mono S,fun b t ↦ B₁.ends _ (S t)⟩)
    (fun b o ↦ W b (S o) _ (Nat.lt_succ_of_le l)) (fun b o ↦ E _ (ball_subset_closedBall o) _ l)
  · apply T₀.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ J]
    rw [Ω.final] at h
    linarith only [mul_le_mul_of_nonneg_left h p.le]
  · rwa [show (1:ℝ)/2*R/2=R/4 by ring]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
