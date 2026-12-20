module

public import MandelbrotArea.RimReturnPlaneMotionRatioLimit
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
# Full parameter rigidity of the lag derivative at neutral revisits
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

/-- Any limit of phase derivatives on the parameter disk is analytic.
Its absolute value is at least one near the origin. -/
public theorem slope_limit (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun v ↦ lagSlope c (κ₀ v) (I₀ v) (J₁ v)) G
        (L:Filter ι) (ball 0 1) ∧ ∀ᶠ z in 𝓝 (0:ℂ), 1 ≤ ‖G z‖ := by
  obtain ⟨G,g,Y⟩ := model_limit L s b₀ t e (w _ one_pos)
  have V := revisit_flat L s f b₀ t e w
  have D := Y.div₀ V g.continuousOn continuousOn_const (fun _ _ ↦ one_ne_zero)
  have H : TendstoLocallyUniformlyOn (fun v ↦ lagSlope c (κ₀ v) (I₀ v) (J₁ v)) G
      (L:Filter ι) (ball 0 1) := by
    apply (D.congr_right (g:=G) (fun z _ ↦ div_one _)).congr_inseparable
    filter_upwards [w _ one_pos] with v h y u
    obtain ⟨A,B₁⟩ := slope_identity s h.2.first.le h.2.last u
    apply Inseparable.of_eq
    exact (congrArg (fun x ↦ x / relativeVisit c (κ₀ v) (I₀ v) (J₁ v) y) A).trans
      (mul_div_cancel_right₀ _ B₁)
  refine ⟨G,g,H,?_⟩
  obtain ⟨d,p,q,F⟩ := no_contraction L s f b₀ t e w
  filter_upwards [ball_mem_nhds (0:ℂ) p] with x m
  have U := (H.tendsto_at (ball_subset_ball q.le m)).norm
  by_contra! N
  let δ := (1-‖G x‖)/2
  have P : 0 < δ := half_pos (sub_pos.mpr N)
  have X : δ < 1 := by unfold δ; linarith only [norm_nonneg (G x)]
  have A : 1-δ ≤ ‖G x‖ := by
    apply ge_of_tendsto U
    filter_upwards [F δ P X] with v h
    exact (h (atScale c (κ₀ v) x) (by
      rw [mem_ball,scale_distance s,mul_comm]
      exact mul_lt_mul_of_pos_right (mem_ball_zero_iff.mp m)
        (proximity_pos s.exceptional_mem.2 _))).le
  unfold δ at A
  linarith only [A,N]

/-- In the neutral case the entire limiting phase derivative
is a single unit complex number. -/
public theorem neutral_slope (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      (L:Filter ι) (𝓝 1)) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧
      TendstoLocallyUniformlyOn (fun v ↦ lagSlope c (κ₀ v) (I₀ v) (J₁ v))
        (fun _ ↦ μ) (L:Filter ι) (ball 0 1) := by
  obtain ⟨G,g,H,A⟩ := slope_limit L s f b₀ t e w
  have M := mem_ball_self (x:=(0:ℂ)) one_pos
  have F := (H.tendsto_at M).norm
  have N : ‖G 0‖ = 1 := by
    apply tendsto_nhds_unique F
    simpa only [lagSlope,atScale,mul_zero,add_zero] using Z
  have D : ∀ᶠ y in 𝓝 (0:ℂ), DifferentiableAt ℂ G y :=
    (eventually_mem_set.mpr (isOpen_ball.mem_nhds M)).mono fun y o ↦ (g y o).differentiableAt
  have C : IsLocalMin (norm ∘ G) 0 := by
    filter_upwards [A] with x h
    exact N.trans_le h
  have E := (Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm D C).resolve_right
    (fun h ↦ by rw [h,norm_zero] at N; exact zero_ne_one N)
  refine ⟨_,N,H.congr_right ?_⟩
  exact g.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected M E

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
