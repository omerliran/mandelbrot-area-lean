module

public import MandelbrotArea.RimReturnPlaneDuoUnstableLimit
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
# The return limit cannot be linearized to a rotation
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

namespace Revisit

public lemma Unstable.no_stable_basis (f : Unstable G) :
    ¬ ∀ r : ℝ, 0 < r → ∃ V ∈ 𝓝 (0:ℂ), V ⊆ ball 0 r ∧ MapsTo G V V := by
  intro h
  obtain ⟨r,p,W⟩ := f
  obtain ⟨V,v,y,U⟩ := h r p
  obtain ⟨d,q,u⟩ := Metric.mem_nhds_iff.mp v
  obtain ⟨z,m,k,b⟩ := W d q
  exact b.not_gt (mem_ball_zero_iff.mp (y (U.iterate m (u (mem_ball_zero_iff.mpr k)))))

/-- Analytic changes of coordinates cannot conjugate the limiting return
near the origin to a rotation or a linear contraction. -/
public theorem Unstable.no_linearization (f : Unstable G) (p : 0 < R)
    (a : AnalyticOnNhd ℂ H (ball 0 R)) (i : InjOn H (ball 0 R))
    (y : H 0 = 0) (q : ‖z‖ ≤ 1) :
    ¬ ∀ w ∈ ball (0:ℂ) R, G (H w) = H (z*w) := by
  intro h
  apply f.no_stable_basis
  intro r u
  have m : (0:ℂ) ∈ ball 0 R := mem_ball_self p
  have D := (a _ m).continuousAt
  obtain ⟨d,b,e⟩ := Metric.mem_nhds_iff.mp (D.preimage_mem_nhds
    (show ball 0 r ∈ 𝓝 (H 0) by rw [y];exact ball_mem_nhds _ u))
  let t := min R d
  have v : 0 < t := lt_min p b
  have l : ball (0:ℂ) t ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  refine ⟨H '' ball 0 t,?_,image_subset_iff.mpr
    ((ball_subset_ball (min_le_right _ _)).trans e),?_⟩
  · have L := koebe_quarter' (a.mono l) (i.mono l)
    rw [y] at L
    have N := norm_pos_iff.mpr (i.deriv_ne_zero isOpen_ball m (a _ m))
    exact mem_of_superset (ball_mem_nhds _ (by positivity)) L
  rintro _ ⟨w,j,rfl⟩
  rw [h w (l j)]
  exact mem_image_of_mem _ (mem_ball_zero_iff.mpr (by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) q).trans_lt (mem_ball_zero_iff.mp j)))

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
