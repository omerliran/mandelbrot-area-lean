module

public import MandelbrotArea.RimReturnPlaneFlatUniversal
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
# Stationarity of the limiting multiplier on the parameter disk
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
open Reach
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

/-- On the full nearest-center disk the limiting multiplier has
zero derivative at the center, even if its modulus exceeds one. -/
public theorem stationary (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun v ↦ Revisit.lagSlope c (κ₀ v) (I₀ v) (J₁ v)) G
        (L:Filter ι) (ball 0 1) ∧ (∀ z ∈ ball (0:ℂ) 1, 1 ≤ ‖G z‖) ∧
      deriv G 0 = 0 := by
  obtain ⟨G,g,H,X⟩ := Revisit.exterior_slope L s f b₀ t e w
  have U := Revisit.revisit_flat L s f b₀ t e w
  have M := mem_ball_self (x:=(0:ℂ)) one_pos
  have V : TendstoLocallyUniformlyOn (fun v ↦ Revisit.modelRatio c (κ₀ v) (I₀ v) (J₁ v))
      G (L:Filter ι) (ball 0 1) := by
    have Q := H.mul₀ U g.continuousOn continuousOn_const
    apply (Q.congr_right (g:=G) (fun y _ ↦ mul_one _)).congr_inseparable
    filter_upwards [w _ one_pos] with v h y t
    exact Inseparable.of_eq (Revisit.slope_identity s h.2.first.le h.2.last t).1.symm
  have D := V.deriv ((w _ one_pos).mono fun _ y ↦
    (Revisit.ratio_regular s (y.2.first.le.trans y.2.last) _).differentiableOn) isOpen_ball
  have R := ((D.tendsto_at M).div (V.tendsto_at M)
    (norm_pos_iff.mp (one_pos.trans_le (X _ M)))).norm
  have K : Tendsto (fun v ↦ proximity c (κ₀ v)*‖rate c (I₀ v)-rate c (J₁ v)‖)
      (L:Filter ι) (𝓝 ‖deriv G 0 / G 0‖) := by
    apply R.congr'
    filter_upwards with i
    change ‖deriv (Revisit.modelRatio c (κ₀ i) (I₀ i) (J₁ i)) 0 /
        Revisit.modelRatio c (κ₀ i) (I₀ i) (J₁ i) 0‖ = _
    rw [Revisit.model_derivative s,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (proximity_pos s.exceptional_mem.2 _).le,norm_sub_rev]
  have A := norm_eq_zero.mp (tendsto_nhds_unique K (all_rates L s f b₀ t e w))
  exact ⟨G,g,H,X,(div_eq_zero_iff.mp A).resolve_right
    (norm_pos_iff.mp (one_pos.trans_le (X _ M)))⟩

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
