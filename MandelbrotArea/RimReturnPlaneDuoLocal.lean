module

public import MandelbrotArea.RimReturnPlaneDuoAction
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
# One collision location for the analytic limit and the orbit action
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

/-- The local dynamics in coordinates based at the limiting collision x. -/
public structure LocalReturn (U : Set ℂ) (x : ℂ) (G : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  analytic : AnalyticOnNhd ℂ G (ball 0 R)
  injective : InjOn G (ball 0 R)
  fixes : G 0 = 0
  slope : 1 ≤ ‖deriv G 0‖
  unstable : Revisit.Unstable G
  forward : ∀ z ∈ U, dist z x < R → G (z-x)+x ∈ U

variable {Q : ℕ → ℕ → Prop}

public theorem Focused.limit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (h : Focused (L:Filter ι) c κ₀ B T η Q x) :
    ∃ I J : ι → ℕ, ∃ G : ℂ → ℂ, ∃ R : ℝ,
      let Y := fun v ↦ Revisit.lagMap c (κ₀ v) (I v) (J v)
      Tendsto (fun v ↦ Moment.point c (κ₀ v) (I v)) (L:Filter ι) (𝓝 x) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι),
        Shielded c (κ₀ v) B ∧ Revisit c (κ₀ v) (I v) (J v) T η ε ∧ Q (κ₀ v) (I v)) ∧
      LocalReturn (postLimit (L:Filter ι) c κ₀) x G R ∧
      TendstoLocallyUniformlyOn Y G (L:Filter ι) (ball 0 R) ∧
      Tendsto (fun v ↦ deriv (Y v) 0) (L:Filter ι) (𝓝 (deriv G 0)) := by
  obtain ⟨I,J,U,V⟩ := h.indices
  obtain ⟨G,R,p,a,i,z,v,m,u,d⟩ := Revisit.analytic_limit L s b t e (κ₀:=κ₀)
    (ν₀:=I) (σ₀:=J) fun _ q ↦ (V _ q).mono fun _ w ↦ ⟨w.1,w.2.1⟩
  refine ⟨I,J,G,R,U,V,⟨p,a,i,z,v,m,?_⟩,u,d⟩
  intro y g W
  rw [dist_eq_norm] at W
  exact Revisit.forward s U (regular u a isOpen_ball (mem_ball_zero_iff.mpr W)) g

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
