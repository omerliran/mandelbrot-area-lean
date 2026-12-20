module

public import MandelbrotArea.RimReturnPlaneMotionAround
public import MandelbrotArea.RimReturnPlaneMotionLimit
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
# A rigid alternative to coverage at expanding returns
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

/-- If coverage fails, the ratio of visits at every expanding
close return tends to one locally uniformly on the entire normalized
open disk free of earlier centers. -/
public theorem expanding_flat (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (f : ¬Ample c) :
    TendstoLocallyUniformlyOn (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v))
      (fun _ ↦ 1) (L:Filter ι) (ball 0 1) := by
  obtain ⟨G,g,v⟩ := relative_limit L s b₀ t (w _ one_pos)
  apply v.congr_right
  by_contra N
  apply f
  apply circle_coverage L s b₀ t e p w a
  intro D q
  obtain ⟨r,θ,r₀,r₁,θ₀,H⟩ := circles one_pos g N v q
  refine ⟨θ,θ₀,?_⟩
  filter_upwards [H,w 1 one_pos] with i o y
  have S := Contacts.proximity_pos s.exceptional_mem.2 (κ₀ i)
  refine ⟨_,mul_pos r₀ S,mul_le_mul_of_nonneg_right r₁ S.le,?_⟩
  intro b m
  obtain ⟨z,h,rfl⟩ := scale_sphere s m
  rw [relative_at_one y.2.first.le]
  exact o z h

/-- Thus one observation anywhere inside the open disk
that stays separated from one is enough for coverage. -/
public theorem expanding_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (p : 0 < δ)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (a : ∀ᶠ v in (L:Filter ι),
      1+2*δ ≤ ‖deriv ((quad c)^[J₁ v-I₀ v]) (critical (I₀ v) c)‖)
    (z : x ∈ ball (0:ℂ) 1)
    (g : ¬Tendsto (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v) x)
        (L:Filter ι) (𝓝 1)) : Ample c := by
  by_contra h
  exact g ((expanding_flat L s b₀ t e p w a h).tendsto_at z)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
