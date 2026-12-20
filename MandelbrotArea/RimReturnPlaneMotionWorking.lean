module

public import MandelbrotArea.RimReturnPlaneMotionExpansion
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
# Choosing the phase disk before the parameter disk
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
variable {Φ : ℂ → ℂ → ℂ}

public lemma Stretch.trim (h : Stretch f x R L M) (p : 0 < r) (q : r ≤ R) :
    Stretch f x r L M :=
  ⟨h.factor,p,h.regular.mono (ball_subset_ball q),
    fun z a ↦ h.slope z (ball_subset_ball q a),
    fun z a w b ↦ h.growth z (ball_subset_ball q a) w (ball_subset_ball q b)⟩

/-- A single choice of phase radius works on every sufficiently
small parameter disk. -/
public theorem working_disk (p : 0 < δ) (q : 0 < ρ) (b₀ : 0 < M) :
    ∃ d r K : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 0 < r ∧ r ≤ 1 ∧ 0 < K ∧
      ∀ {Φ : ℂ → ℂ → ℂ} {c x : ℂ} {R D : ℝ},
        LocalFamily Φ c x R ρ M → 1+2*δ ≤ ‖deriv (Φ c) x‖ →
        dist (Φ c x) x ≤ δ*r/4 → D ≤ d*R →
        (∀ a ∈ ball c (2*D), ∀ z ∈ closedBall x (2*r), ‖Φ a z‖ ≤ M) ∧
        (∀ a ∈ closedBall c D, Stretch (Φ a) x (2*r) (1+δ) K) ∧
        ∀ a ∈ closedBall c D, r + dist (Φ a x) x < (1+δ)*r := by
  obtain ⟨u,t,K,u₀,u₁,t₀,t₁,K₀,F⟩ := sustained p q b₀
  let r := min (t/2) 1
  have r₀ : 0 < r := by unfold r; positivity
  have r₁ : 2*r ≤ t := by linarith only [show r ≤ t/2 from min_le_left ..]
  let d := min u (δ*r/4/(2*M))
  have d₀ : 0 < d := by unfold d; positivity
  have d₁ : d ≤ u := min_le_left ..
  have d₂ : 2*M*d ≤ δ*r/4 :=
    (le_div_iff₀' (by positivity : 0 < 2*M)).mp (min_le_right ..)
  refine ⟨d,r,K,d₀,d₁.trans u₁,r₀,min_le_right ..,K₀,?_⟩
  intro Φ c x R D h v l w
  have P := h.radius
  have S : D ≤ u*R := w.trans (mul_le_mul_of_nonneg_right d₁ P.le)
  have T : 2*D ≤ R := by
    linarith only [S,mul_le_mul_of_nonneg_right u₁ P.le]
  refine ⟨fun a y z g ↦ h.bound a (ball_subset_ball T y) z
    (closedBall_subset_ball (by linarith only [r₁,t₁,t₀] : 2*r < ρ) g),?_,?_⟩
  · exact fun a y ↦ (F h v ((mem_closedBall.mp y).trans S)).trim (by positivity)
      (by linarith only [t₀,r₁])
  intro a y
  have Y := mem_closedBall.mp y
  have V := h.drift (mem_ball.mpr (by linarith only [T,Y,P] : dist a c < R)) (mem_ball_self q)
  have G := V.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ P).mpr (Y.trans w))
    (by positivity)).trans d₂)
  linarith only [G,l,dist_triangle (Φ a x) (Φ c x) x,mul_pos p r₀]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
