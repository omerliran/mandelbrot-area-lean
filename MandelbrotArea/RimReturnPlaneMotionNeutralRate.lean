module

public import MandelbrotArea.RimReturnPlaneMotionReverse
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
# Coverage by change in logarithmic rates at neutral returns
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
open Powers (model model_analytic)

/-- When the absolute phase multiplier tends to one, failure of
coverage forces the difference of the two logarithmic derivatives of
the models to be small on the nearest-center scale. -/
public theorem neutral_rate (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      (L:Filter ι) (𝓝 1)) :
    Tendsto (fun v ↦ proximity c (κ₀ v) * ‖Prefix.rate c (I₀ v) - Prefix.rate c (J₁ v)‖)
      (L:Filter ι) (𝓝 0) := by
  obtain ⟨d,p,q,H⟩ := power_disk L s f b₀ t e w
  apply Metric.tendsto_nhds.mpr
  intro ε u
  obtain ⟨n,N⟩ := exists_nat_gt (16/(ε*d))
  have n₀ : (0:ℝ) < n := lt_trans (by positivity) N
  have n₁ : 0 < n := by exact_mod_cast n₀
  have X := (neutral_power L s f b₀ t e w Z n).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  filter_upwards [w _ one_pos,H n,X] with v g h y
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have C : Schottky.clear c (d*proximity c (κ₀ v)) (κ₀ v+1) :=
    fun b x ↦ gap_clear _ _ _ (ball_subset_ball (mul_le_of_le_one_left S.le q.le) x)
  have A := power_slope C (mul_pos p S) (g.2.first.le.trans g.2.last) g.2.last n n₁ h
  have B₁ := (le_div_iff₀ (mul_pos p S)).mp A
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (n:ℝ)*d by positivity)
  have E := (div_lt_iff₀ (mul_pos u p)).mp N
  change (1:ℝ)/2 < ‖model (I₀ v) c / model (J₁ v) c‖ ^ n at y
  have F := mul_le_mul_of_nonneg_right y.le
    (show 0 ≤ (n:ℝ)*‖Prefix.rate c (I₀ v) - Prefix.rate c (J₁ v)‖*(d*proximity c (κ₀ v))
     by positivity)
  linarith only [E,B₁,F]

public theorem neutral_rate_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (Z : Tendsto (fun v ↦ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
      (L:Filter ι) (𝓝 1))
    (p : 0 < ε) (h : ∃ᶠ v in (L:Filter ι),
      ε ≤ proximity c (κ₀ v) * ‖Prefix.rate c (I₀ v) - Prefix.rate c (J₁ v)‖) : Ample c := by
  by_contra f
  obtain ⟨v,y,g⟩ := (h.and_eventually
    ((neutral_rate L s f b₀ t e w Z).eventually (gt_mem_nhds p))).exists
  exact (not_lt.mpr y) g

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
