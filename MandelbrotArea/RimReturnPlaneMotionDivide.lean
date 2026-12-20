module

public import MandelbrotArea.RimReturnPlaneMotionRedirect
public import MandelbrotArea.RimReturnPlaneMotionThrough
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
# Rigidity at every strong revisit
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

/-- All strong close revisits have a common disk of backward
orbits, including those with asymptotically neutral multiplier. -/
public theorem always_approach (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ Approach (L:Filter ι) c κ₀ I₀ J₁ d := by
  by_cases h : ∀ m : ℕ, ∀ᶠ v in (L:Filter ι), m*(J₁ v-I₀ v) ≤ κ₀ v
  · exact ⟨1,one_pos,le_rfl,short_approach L s b₀ t e w h⟩
  push Not at h
  obtain ⟨m,h⟩ := h
  obtain ⟨A,a,F⟩ := FlightWindow.source b₀
  obtain ⟨R,M,P,g,H⟩ := step_control s b₀ t e w
  have U := one_pos.trans_le a
  have V := one_pos.trans_le g
  obtain ⟨r,p,o,B₁⟩ := interior_ring L s b₀ t e w h
    (lt_min P (one_div_pos.mpr U)) g
  have E := o.trans (min_le_left ..)
  have Y := (le_div_iff₀ U).mp (o.trans (min_le_right ..))
  have T₁ : r ≤ R := by linarith only [E,p,mul_pos V p]
  have Z : ∀ᶠ v in (L:Filter ι), (M+1)*r*‖critical (κ₀ v) c‖ < ‖critical (I₀ v) c‖ := by
    filter_upwards [w _ one_pos] with v J
    have Ω := F s J.1 (norm_nonneg _)
    have C := Ω.earlier _ (J.2.first.le.trans J.2.last)
    rw [Ω.final] at C
    have b := norm_pos_iff.mpr (s.no_center (κ₀ v))
    apply lt_of_mul_lt_mul_left _ U.le
    linarith only [C,mul_le_mul_of_nonneg_right Y b.le,mul_pos (mul_pos U p) b]
  obtain ⟨x,X⟩ := common_exits L (isCompact_closedBall _ _)
    (by positivity : 0 < r/128) p (fun _ u y ↦ exits_all L s b₀ t e w p g T₁ Z (H r p) u y)
  exact common_approach L s b₀ t e w p g E B₁ (H r p) X

/-- Rigidity of the ratio on the full open disk of normalized
parameters. The phase multiplier need not be expanding. -/
public theorem revisit_flat (L : Ultrafilter ι) (s : InfiniteReturns c) (f : ¬Ample c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) :
    TendstoLocallyUniformlyOn (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v))
      (fun _ ↦ 1) (L:Filter ι) (ball 0 1) := by
  obtain ⟨_,p,o,u⟩ := always_approach L s b₀ t e w
  exact approach_flat L s f b₀ t e w p o u

/-- A single nonflat observation gives coverage. -/
public theorem revisit_coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (z : x ∈ ball (0:ℂ) 1)
    (g : ¬Tendsto (fun v ↦ relativeVisit c (κ₀ v) (I₀ v) (J₁ v) x)
        (L:Filter ι) (𝓝 1)) : Ample c := by
  by_contra f
  exact g ((revisit_flat L s f b₀ t e w).tendsto_at z)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
