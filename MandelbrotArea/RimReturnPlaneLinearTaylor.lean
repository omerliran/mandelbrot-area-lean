module

public import MandelbrotArea.RimReturnPlaneLinearLine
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# An estimate for directional first-order errors on expanding disks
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

namespace Clear
namespace Linear

/-- Cauchy estimate on lines, in units of the original direction. -/
public lemma first_error (e : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {F : ℂ → ℂ} {X : ℝ}, 0 ≤ X →
      AnalyticOnNhd ℂ F univ →
      (∀ z ∈ ball (0:ℂ) T, ‖F z-F 0‖ ≤ 12*‖z‖*X) →
        ‖F 1-F 0-deriv F 0‖ ≤ ε*X := by
  let T := max 8 (784/ε)
  have t : 8 ≤ T := le_max_left ..
  have p : 0 < T := by linarith only [t]
  have w : 784 ≤ T*ε := (div_le_iff₀ e).mp (le_max_right ..)
  refine ⟨T,by linarith only [t],?_⟩
  intro F X x a H
  have D : ∀ z ∈ ball (0:ℂ) (T/2), ‖deriv F z‖ ≤ 48*X := by
    intro z J
    have V := Revisit.half_derivative p
      (show AnalyticOnNhd ℂ (fun y ↦ F y-F 0) (ball 0 T) from
        fun y _ ↦ (a y (mem_univ _)).sub analyticAt_const)
      (M:=12*T*X) (fun y Q ↦
        (H y Q).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp Q).le (by norm_num)) x))
      (ball_subset_closedBall J)
    rw [deriv_sub_const,le_div_iff₀ p] at V
    apply le_of_mul_le_mul_right _ p
    linarith only [V]
  let G := fun z : ℂ ↦ F z-z*deriv F 0
  have Y (z : ℂ) : HasDerivAt G (deriv F z-deriv F 0) z := by
    simpa only [one_mul] using (a z (mem_univ _)).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' z).mul_const (deriv F 0))
  have Z (z) (J : z ∈ ball (0:ℂ) 2) : ‖deriv G z‖ ≤ ε*X := by
    rw [(Y z).deriv]
    rcases x.eq_or_lt with g|g
    · have I := D z (ball_subset_ball (by linarith only [t]) J)
      have A := D 0 (mem_ball_self (half_pos p))
      linarith only [I,A,g,norm_sub_le (deriv F z) (deriv F 0),congrArg (ε*·) g]
    have V := local_variation p (a.deriv.mono (subset_univ _))
      (B:=49*X) (fun y Q ↦ (D y Q).trans_lt (by linarith only [g]))
      (show 2 ≤ T/4 by linarith only [t]) J
    rw [div_mul_eq_mul_div,lt_div_iff₀ p] at V
    apply le_of_mul_le_mul_right _ p
    linarith only [V,mul_le_mul_of_nonneg_right w x]
  have E := (convex_ball (0:ℂ) 2).norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (Y z).differentiableAt) Z (mem_ball_self (by norm_num))
    (show (1:ℂ) ∈ ball 0 2 by rw [mem_ball_zero_iff];norm_num)
  simp only [G,sub_zero,norm_one,mul_one,one_mul,zero_mul] at E
  rwa [sub_right_comm]
end Linear
end Clear

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
