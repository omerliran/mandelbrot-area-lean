module

public import MandelbrotArea.RimReturnPlaneDuoInterior
public import MandelbrotArea.RimReturnPlaneFlightLoose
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
# Short returns control trajectories reaching a fixed target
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

/-- Every point in a neighborhood reaches one fixed target by the time
of the shielded visit. The first entry times can vary within the disk. -/
@[expose] public def lands (c : ℂ) (k : ℕ) (z : ℂ) (r : ℝ) (S : Set ℂ) :=
  ∀ w ∈ closedBall (critical k c*z) (‖critical k c‖*r),
    ∃ n ≤ k, (quad c)^[n] w ∈ physical (critical k c) S

@[expose] public def reaches (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (O : Set ℂ) : Set ℂ :=
  {z | ∃ S ⊆ O, IsCompact S ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, lands c (κ₀ i) z r S}

public lemma more (j : O ⊆ W) : reaches l c κ₀ O ⊆ reaches l c κ₀ W := by
  rintro z ⟨S,T,e,r,p,v⟩
  exact ⟨S,T.trans j,e,r,p,v⟩

public lemma lands.subset (h : lands c k z r S) (a : closedBall w R ⊆ closedBall z r)
    (v : critical k c ≠ 0) : lands c k w R S := by
  intro y d
  have m := norm_pos_iff.mpr v
  apply h
  have i : y/critical k c ∈ closedBall w R := by
    rw [mem_closedBall,Plane.shifted v,div_le_iff₀ m,mul_comm R]
    exact mem_closedBall.mp d
  have b := a i
  rwa [mem_closedBall,Plane.shifted v,div_le_iff₀ m,mul_comm r] at b

public lemma opened (s : InfiniteReturns c) : IsOpen (reaches l c κ₀ O) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨S,T,e,r,p,v⟩
  refine ⟨r/2,half_pos p,fun w j ↦ ⟨S,T,e,r/2,half_pos p,?_⟩⟩
  exact v.mono fun _ h ↦ h.subset (closedBall_subset_closedBall'
    (by linarith only [mem_ball.mp j])) (s.no_center _)

public lemma lands.fast (h : lands c k z r S) (e : R ≤ r) (d : Short c k z R) :
    Fast c (physical (critical k c) S) (critical k c*z) (‖critical k c‖*R) (‖critical k c‖*R) := by
  intro w j n p q f
  obtain ⟨m,b,a⟩ := h w (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_left e (norm_nonneg _)) j)
  exact d w j _ p ((le_of_not_gt fun t ↦ f m t a).trans b) q

end Reach

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
