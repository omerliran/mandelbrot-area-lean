module

public import MandelbrotArea.RimReturnPlaneMotionPlane
public import MandelbrotArea.RimReturnPlaneDuoHorizon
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
# Persistence of open disks in the normalized complement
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

/-- Any hole for the scaled prefix stays a hole, with a fixed loss
of radius, through arbitrarily many fixed additional lags. -/
public theorem keep_hole (s : InfiniteReturns c) (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (p : 0 < d) (f : ∀ᶠ v in l, ∀ i ≤ κ₀ v,
      d ≤ dist (critical i c / critical (κ₀ v) c) x) :
    x ∈ openTargets l c κ₀ (fun v ↦ J₁ v - I₀ v) := by
  obtain ⟨L,a,H⟩ := horizon b₀ t e
  have q := zero_lt_one.trans a
  let α := d/(2*(d+‖x‖))
  have r : 0 < α := by unfold α; positivity
  have A : α*(d+‖x‖) = d/2 := by unfold α; field_simp
  have O : α ≤ 1 := by
    unfold α
    apply (div_le_one (by positivity)).mpr
    linarith only [p,norm_nonneg x]
  refine ⟨d/2,half_pos p,?_⟩
  intro m
  let ε := α/L^(m+1)
  have E : 0 < ε := by unfold ε; positivity
  have F : L^(m+1)*ε = α := mul_div_cancel₀ _ (by positivity)
  filter_upwards [f,w ε E] with v j u n y
  have S := u.2.last
  have G : n ≤ κ₀ v + m*(κ₀ v+1 - I₀ v) :=
    y.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  obtain ⟨i,h,Z⟩ := H s u.1 u.2 E (F.trans_le O) G
  rw [F] at Z
  by_contra! Q
  let z := Moment.point c (κ₀ v) n
  let z₁ := Moment.point c (κ₀ v) i
  change dist z x < d/2 at Q
  have T₀ := dist_triangle z x 0
  rw [dist_zero_right,dist_zero_right] at T₀
  have B₁ : ‖z‖ ≤ d+‖x‖ := by linarith only [Q,p,T₀]
  have P : d ≤ dist z₁ x := j _ h
  change dist z z₁ ≤ α*‖z‖ at Z
  linarith only [P,Z,A,Q,dist_triangle z₁ z x,dist_comm z₁ z,
    mul_le_mul_of_nonneg_left B₁ r.le]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
