module

public import MandelbrotArea.RimReturnPlaneDuoTrial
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
# Preservation of the limiting punctures on growing time intervals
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

variable {u₀ : ℕ} {ε₀ : ι → ℝ}

/-- Uniform relative proximity to the prefix preserves the analytic domain
when additional orbit points are included. -/
public theorem same_domain
    (h : ∀ᶠ i in l, κ₀ i < ν₀ i)
    (e : Tendsto ε₀ l (𝓝 0))
    (a : ∀ᶠ i in l, ∀ n < ν₀ i, ∃ w ≤ κ₀ i,
      dist (Moment.point c (κ₀ i) n) (Moment.point c (κ₀ i) w) ≤
        ε₀ i * ‖Moment.point c (κ₀ i) n‖) :
    domain l c κ₀ ν₀ = domain l c κ₀ (fun i ↦ κ₀ i+1) := by
  ext x
  constructor
  · rintro ⟨r,p,F⟩
    refine ⟨r,p,?_⟩
    filter_upwards [F,h] with i f H
    exact ⟨f.1,fun n g ↦ f.2 n (by omega)⟩
  rintro ⟨r,p,F⟩
  have E := e.mul_const (‖x‖+r)
  rw [zero_mul] at E
  refine ⟨r/2,half_pos p,?_⟩
  filter_upwards [F,a,E.eventually (gt_mem_nhds (half_pos p))] with i f P V
  refine ⟨(half_le_self p.le).trans f.1,?_⟩
  intro n g
  obtain ⟨w,W,Z⟩ := P n g
  by_contra! y
  change dist (Moment.point c (κ₀ i) n) x < r/2 at y
  have K := dist_triangle (Moment.point c (κ₀ i) n) x 0
  rw [dist_zero_right,dist_zero_right] at K
  have d : ‖Moment.point c (κ₀ i) n‖ ≤ ‖x‖+r := by linarith only [K,p,y]
  have Y : dist (Moment.point c (κ₀ i) n) (Moment.point c (κ₀ i) w) < r/2 := by
    rcases le_total (ε₀ i) 0 with s|s
    · exact (Z.trans (mul_nonpos_of_nonpos_of_nonneg s (norm_nonneg _))).trans_lt (half_pos p)
    exact (Z.trans (mul_le_mul_of_nonneg_left d s)).trans_lt V
  have J : r ≤ dist (Moment.point c (κ₀ i) w) x := f.2 w (Nat.lt_succ_of_le W)
  linarith only [Y,J,y,dist_triangle_left (Moment.point c (κ₀ i) w) x (Moment.point c (κ₀ i) n)]

public theorem extend (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T)
    (e : 0 < η) (u₀ : ℕ) :
    ∃ A : ℝ, 1 < A ∧ ∀ {ε₀ : ι → ℝ} {m : ι → ℕ},
    (∀ᶠ i in l, 0 < ε₀ i ∧ InteriorTrial c B T R η u₀ (ε₀ i) (κ₀ i)) →
    Tendsto (fun i ↦ A^(m i+1)*ε₀ i) l (𝓝 0) →
    domain l c κ₀ (fun i ↦ κ₀ i + m i * (κ₀ i+1) + 1) =
      domain l c κ₀ (fun i ↦ κ₀ i+1) := by
  obtain ⟨A,a,F⟩ := trial_horizon b t e u₀
  refine ⟨A,a,?_⟩
  intro ε₀ m h E
  refine same_domain (Eventually.of_forall (fun i ↦ by omega)) E ?_
  filter_upwards [h,E.eventually (ge_mem_nhds zero_lt_one)] with i H G n y
  exact F s H.2 H.1 G (Nat.le_of_lt_succ y)

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
