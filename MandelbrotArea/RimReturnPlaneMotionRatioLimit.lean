module

public import MandelbrotArea.RimReturnPlaneMotionRatioRange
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
# Analytic limits of normalized dynamical derivatives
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
open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

public theorem model_limit (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun v ↦ modelRatio c (κ₀ v) (I₀ v) (J₁ v)) G
        (L:Filter ι) (ball 0 1) := by
  let Z (v : ι) := modelRatio c (κ₀ v) (I₀ v) (J₁ v)
  have V : ∀ᶠ v in (L:Filter ι), AnalyticOnNhd ℂ (Z v) (ball 0 1) :=
    w.mono fun _ y ↦ ratio_regular s (y.2.first.le.trans y.2.last) _
  have A : Holomorphic (L:Filter ι) Z (ball 0 1) := by
    intro z h
    obtain ⟨r,p,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds h)
    exact ⟨r,p,V.mono fun _ y ↦ y.mono k⟩
  have J : ball (0:ℂ) 1 ⊆ regularSet (L:Filter ι) Z := by
    intro z h
    obtain ⟨r,p,q⟩ := exists_between (mem_ball_zero_iff.mp h)
    obtain ⟨M,F⟩ := ratio_ceiling b₀ t e ((norm_nonneg _).trans_lt p) q
    refine ⟨ball 0 r,isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr p),M,?_⟩
    filter_upwards [w] with v y
    exact F s y.1 y.2
  obtain ⟨G,H,U⟩ := regular_limit L A isOpen_ball J
  exact ⟨G,H,uniform V isOpen_ball J (f:=G)
    (fun z h ↦ (U z h).comp tendsto_id tendsto_const_nhds)⟩


@[expose] public def lagSlope (c : ℂ) (k i j : ℕ) (z : ℂ) :=
  let a := atScale c k z
  deriv ((quad a)^[j-i]) (critical i a)

public lemma slope_identity (s : InfiniteReturns c) (l : i ≤ j) (u : j ≤ k)
    (v : z ∈ ball (0:ℂ) 1) :
    modelRatio c k i j z = lagSlope c k i j z * relativeVisit c k i j z ∧
    relativeVisit c k i j z ≠ 0 := by
  have S := proximity_pos s.exceptional_mem.2 k
  have W : atScale c k z ∈ ball c (proximity c k) := by
    rw [mem_ball,scale_distance s]
    exact mul_lt_of_lt_one_right S (mem_ball_zero_iff.mp v)
  have A := gap_clear c k
  have X := A _ W _ (Nat.lt_succ_of_le (l.trans u))
  have Y := model_clear A W (l.trans u)
  exact ⟨by rw [modelRatio,model_lag l X,relative_at_one l,mul_div_cancel_right₀ _ Y]; rfl,
    div_ne_zero (A _ W _ (Nat.lt_succ_of_le u)) X⟩

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
