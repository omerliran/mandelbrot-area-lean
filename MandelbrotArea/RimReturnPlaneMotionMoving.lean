module

public import MandelbrotArea.RimReturnPlaneMotionMobile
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
# A moving precritical target for every uniformly expanding revisit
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

/-- At uniformly expanding revisits a precritical target at a fixed
multiple of the lag moves holomorphically over a fixed fraction of
the parameter disk. It remains close to the first marked visit and
its landing derivative is bounded uniformly on that fraction. -/
public theorem moving_landing (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (h : 0 < θ) (o : θ ≤ 1) :
    ∃ m : ℕ, ∃ d C : ℝ, 0 < m ∧ 0 < d ∧ d ≤ 1/4 ∧ 0 < C ∧
      ∀ᶠ v in (L:Filter ι), ∃ Y, Mobile c (κ₀ v) (I₀ v) (m*(J₁ v-I₀ v)) θ d C Y := by
  obtain ⟨A,r,F⟩ := FlightWindow.source b₀
  have R := one_pos.trans_le r
  let ρ := θ/2/A
  have P : 0 < ρ := by unfold ρ; positivity
  obtain ⟨m,K,n,q,H⟩ := tame L s b₀ t e p w a P
  obtain ⟨ε,V,E,v,G⟩ := slow_at_lag b₀ t e P m
  obtain ⟨d,C,D,b,L₀,U⟩ := mobile_of_slow m b₀ t e h o q v
  refine ⟨m,d,C,n,D,b,L₀,?_⟩
  filter_upwards [H,w _ (lt_min E D)] with j X y
  obtain ⟨z,Z,J,T₀⟩ := X
  have O := F s y.1 (norm_nonneg _)
  have Q := O.earlier _ (y.2.first.le.trans y.2.last)
  apply U s y.1 y.2 (min_le_right ..) n
    (G s y.1 y.2 (min_le_left ..) Z J T₀)
  apply J.trans
  unfold ρ
  rw [div_mul_eq_mul_div,div_le_iff₀ R]
  linarith only [mul_le_mul_of_nonneg_left Q h.le]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
