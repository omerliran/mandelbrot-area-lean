module

public import MandelbrotArea.RimReturnPlaneLagUniform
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
# Complex multiplier and displacement estimates before a strong visit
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
namespace ExpansionGap
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

open Bridge
variable {σ₀ J₁ I₀ : ι → ℕ}

open Gap.Rotor Gap.RigidReturn.Extension
variable {ζ₁ κ₁ : ℝ} {q : ℕ} {𝒜 : ℕ → ℝ}

variable {C₁ : ι → ℂ} {a₁ D₁ : ι → ℝ} {L₀' : Ultrafilter ι}

/-- A later visit of bounded size and derivative bounded away from zero
substitutes for a guided chart. Only a fixed time margin for the
short period is used. The displacement bound precedes the choice
of inverse radius and of derivative tolerance. -/
public theorem direction_at (t : 1 ≤ T) (g : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ θ : ℝ, ∃ N : ℕ, 0 < θ ∧ θ ≤ 1 ∧
      ∀ {c : ℂ} {k n i m : ℕ} {L κ α : ℝ}, 0 < α → α ≤ 1 →
        Base c k L → InfiniteReturns c → m ≤ n → n ≤ k → 0 < n →
        dist (critical n c) c ≤ T*L^2 → η ≤ ‖dyn c n‖ →
        Balanced c k i m L A κ (θ*α) α → (i-m)*N ≤ k+1 →
        dist (mulAt c (critical m c) (i-m)) 1 < ε ∧
        δ*(‖dyn c m‖*L^2) ≤ dist (critical i c) (critical m c) := by
  obtain ⟨δ,r,U⟩ := obstruct_zoom t g
  refine ⟨δ/2,half_pos r,?_⟩
  intro A ε e
  obtain ⟨θ,N,u,a,F⟩ := affine_finite (T:=16*A) one_pos r e
  refine ⟨θ,N,u,a,?_⟩
  intro c k n i m L κ α p v₀ H s l b y v j Y D
  have r₀ := mul_le_of_le_one_right u.le v₀
  have Z₀ := Y.mono r₀
  obtain ⟨V,W⟩ := Z₀.ratio s
  have J₀ := balanced_error H s Y (r₀.trans a)
  obtain ⟨J,Z⟩ := F (Z₀.shift H.pos s a) V W (by
    intro w C
    rw [one_mul]
    have R := J₀ w (by linarith only [mul_lt_mul_of_pos_left C p])
    apply le_of_mul_le_mul_left _ p
    linarith only [R])
    (fun _ q w ↦ U H s l b y v j (Nat.sub_pos_of_lt Y.stop) q
      ((Nat.mul_le_mul_left _ w).trans D))
  have R : (quad c)^[i-m] (critical m c) = critical i c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel Y.stop.le,critical_eq]
  have P := H.pos
  have M := norm_pos_iff.mpr (s.nonzero m)
  rw [Rotor.zoom_zero,R,norm_div,← dist_eq_norm,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),le_div_iff₀ (by positivity)] at Z
  exact ⟨J,Z⟩

end ExpansionGap
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
