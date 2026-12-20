module

public import MandelbrotArea.RimReturnPlaneMotionCircle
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
# Uniform separation on a small circle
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

variable {Z₁ : ι → ℂ → ℂ}

/-- If the limit is not identically one then, on an arbitrarily small
fixed circle, the family eventually stays uniformly away from one. -/
public theorem circles (p : 0 < R) (v : AnalyticOnNhd ℂ G (ball 0 R))
    (g : ¬EqOn G (fun _ ↦ (1:ℂ)) (ball 0 R))
    (u : TendstoLocallyUniformlyOn Z₁ G l (ball 0 R)) (q : 0 < D) :
    ∃ r θ : ℝ, 0 < r ∧ r ≤ D ∧ 0 < θ ∧
      ∀ᶠ i in l, ∀ z ∈ sphere (0:ℂ) r, θ ≤ dist (Z₁ i z) 1 := by
  have S := mem_ball_self (x:=(0:ℂ)) p
  have F : AnalyticOnNhd ℂ (fun z ↦ G z - 1) (ball 0 R) := v.fun_sub analyticOnNhd_const
  have E : ∀ᶠ z in 𝓝[≠] (0:ℂ), G z ≠ 1 := by
    rcases (F 0 S).eventually_eq_zero_or_eventually_ne_zero with a|a
    · apply (g _).elim
      intro z y
      exact sub_eq_zero.mp (F.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected S a y)
    · exact a.mono fun z t e ↦ t (sub_eq_zero.mpr e)
  obtain ⟨d,h,H⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp E)
  let r := min D (min R d)/2
  have r₀ : 0 < r := by unfold r; positivity
  have r₁ : r ≤ D := by unfold r; linarith only [q,min_le_left D (min R d)]
  have r₂ : r < R := by
    unfold r
    linarith only [p,min_le_right D (min R d),min_le_left R d]
  have r₃ : r < d := by
    unfold r
    linarith only [h,min_le_right D (min R d),min_le_right R d]
  have J : sphere (0:ℂ) r ⊆ ball 0 R := sphere_subset_ball r₂
  have K := isCompact_sphere (0:ℂ) r
  have M : ContinuousOn (fun z ↦ dist (G z) 1) (sphere 0 r) := by
    simp only [dist_eq_norm]
    exact (F.continuousOn.mono J).norm
  obtain ⟨x,X,A⟩ := K.exists_isMinOn (NormedSpace.sphere_nonempty.mpr r₀.le) M
  have x₀ := mem_sphere.mp X
  have U : 0 < dist (G x) 1 := dist_pos.mpr
    (H (lt_of_eq_of_lt x₀ r₃) (show x ≠ 0 from dist_pos.mp (x₀.symm ▸ r₀)))
  have Y := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact K).mp (u.mono J)
  refine ⟨r,_,r₀,r₁,half_pos U,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp Y _ (half_pos U)] with i B z m
  have L : dist (G x) 1 ≤ dist (G z) 1 := A m
  linarith only [L,dist_triangle (G z) (Z₁ i z) 1,B z m,dist_comm (G z) (Z₁ i z)]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
