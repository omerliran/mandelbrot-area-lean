module

public import MandelbrotArea.RimReturnPlaneReachLink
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
# Uniform control between two strong visits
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
namespace Reach

open Duo

/-- Upper control for each prefix map on the same source disk. -/
public lemma entry (Ω : Source c k r R A B δ) (i₀ : i ≤ k)
    (t : ‖Moment.point c k i‖ ≤ T) (v : 0 < ν) (w : 16*ν ≤ 1)
    (h : z ∈ ball c (ν*R)) :
    dist ((quad c)^[i] z/critical k c) (Moment.point c k i) ≤ 8*ν*T := by
  rw [dist_eq_norm,Moment.point,← sub_div]
  exact Revisit.disk_entry Ω i₀ t v w h

public lemma shrink (Ω : Source c k r R A B δ) (w : 16*ν ≤ 1) :
    ball c (ν*R) ⊆ ball c R := by
  have p := Ω.clear.pos
  exact ball_subset_ball (by linarith only [p,mul_le_mul_of_nonneg_right w p.le])

/-- A lower bound for the derivative at a landing controls the
preimage of every smaller output disk. -/
public theorem inverse (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ν) (w : 16*ν ≤ 1)
    (Ω : Source c k r R A B δ) (j₀ : j ≤ k)
    (g : η ≤ ‖dyn c (j+1)‖) (h : ‖Moment.point c k j‖ ≤ T)
    (m : z ∈ ball c R)
    (v : dist ((quad c)^[j] z/critical k c) (Moment.point c k j) ≤ ν*η/(16*T*A)) :
    z ∈ ball c (ν*R) := by
  rw [Moment.point,scale_dist,Ω.final] at v
  obtain ⟨y,f,H⟩ := lift_point t a e w Ω j₀ g h v
  exact Ω.injective j₀ (shrink Ω w f) m H ▸ f

public theorem compare (t : 1 ≤ T) (a : 1 ≤ A) (e : 0 < ν) (w₀ : 16*ν ≤ 1)
    (Ω : Source c k r R A B δ) (l₀ : i ≤ j) (j₀ : j ≤ k)
    (f : η ≤ ‖dyn c (i+1)‖) (g : η ≤ ‖dyn c (j+1)‖)
    (b : ‖Moment.point c k i‖ ≤ T) (h : ‖Moment.point c k j‖ ≤ T)
    (v : dist w (Moment.point c k i) ≤ ν*η/(16*T*A))
    (y : 0 < μ) (u : 16*μ ≤ 1) (d : 8*μ*T < dist w (Moment.point c k i)) :
    μ*η/(16*T*A) < dist ((quad c)^[j-i] (critical k c*w)/critical k c) (Moment.point c k j) ∧
    dist ((quad c)^[j-i] (critical k c*w)/critical k c) (Moment.point c k j) ≤ 8*ν*T := by
  have m := l₀.trans j₀
  have p := Ω.returns.no_center k
  have q : dist (critical k c*w) (critical i c)/r ≤ ν*η/(16*T*A) := by
    rw [← Ω.final,← scale_dist,mul_div_cancel_left₀ _ p]
    exact v
  obtain ⟨z,M,E⟩ := lift_point t a e w₀ Ω m f b q
  rw [← E,← iterate_add_apply,Nat.sub_add_cancel l₀]
  refine ⟨lt_of_not_ge (fun D ↦ d.not_ge ?_),entry Ω j₀ h e w₀ M⟩
  have H := entry Ω m b y u (inverse t a y u Ω j₀ g h (shrink Ω w₀ M) D)
  rwa [E,mul_div_cancel_left₀ _ p] at H

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
