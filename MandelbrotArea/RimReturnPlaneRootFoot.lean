module

public import MandelbrotArea.RimReturnPlaneRootSharp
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
# Simultaneous central entries on every scale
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- The source radius used in the packing estimate. -/
@[expose] public def foot (c x : ℂ) (n : ℕ) (t : ℝ) := (t/4)*‖mulAt c x n‖⁻¹

/-- A family of first entrances with a common clearance. -/
public structure DeepHit (c x : ℂ) (n : ℕ) (t : ℝ) : Prop where
  positive : 0 < t
  clear : Backward.Clear c x n (4*t)
  small : ‖(quad c)^[n] x‖ ≤ t
  inverse : ∃ g, Lift c g ((quad c)^[n] x) n (256*t) ∧ g ((quad c)^[n] x) = x

/-- A single constant works for all the branches at once. -/
public theorem simultaneous :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ ∀ {c x : ℂ} {R : ℝ} {n : ℕ},
      NoShort c n → 0 < R → 0 < n → Backward.Clear c x n R →
      ‖(quad c)^[n] x‖ ≤ d*R → DeepHit c x n (d*R) := by
  obtain ⟨d,p,q,H⟩ := deep
  refine ⟨d,p,q,?_⟩
  intro c x R n s r N U e
  refine ⟨mul_pos p r,fun i h ↦ le_trans ?_ (U i h),e,
    H s r N (fun i h ↦ (half_le_self r.le).trans (U i h)) e⟩
  linarith only [mul_le_mul_of_nonneg_right q r.le,r]

public lemma DeepHit.size (h : DeepHit c x n t) :
    0 < foot c x n t ∧ 256*foot c x n t ≤ ‖x‖ := by
  obtain ⟨g,G,j⟩ := h.inverse
  have Q := G.chain (mem_ball_self G.radius)
  have U := G.slope
  rw [j,(state c x n).2.deriv] at Q
  rw [j] at U
  change ‖mulAt c x n‖*‖deriv g ((quad c)^[n] x)‖ = 1 at Q
  have P := pos_of_mul_pos_left (Q.symm ▸ one_pos) (norm_nonneg _)
  have E : ‖mulAt c x n‖⁻¹ = ‖deriv g ((quad c)^[n] x)‖ :=
    inv_eq_of_mul_eq_one_right Q
  unfold foot
  exact ⟨by have := h.positive; positivity,by rw [E]; linarith only [U]⟩
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
