module

public import MandelbrotArea.RimReturnPlaneMotionVelocity
public import MandelbrotArea.RimReturnPlaneMotionDivide
public import MandelbrotArea.RimReturnPlaneMotionWindow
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
# How slowly the nearest-center distance must change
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

/-- If strong revisits fail to give coverage, no fixed
fraction of the nearest-center distance is lost in any fixed
multiple of the remaining time. -/
public theorem retain_distance (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in (L:Filter ι), Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε)
    (f : ¬Ample c) (m : ℕ) (h : 0 < α) (q : α < 1) :
    ∀ᶠ v in (L:Filter ι), ∀ n ≤ κ₀ v + m*(κ₀ v+1-I₀ v),
      α*proximity c (κ₀ v) ≤ proximity c n := by
  obtain ⟨r,u,y⟩ := exists_between q
  have J := h.trans u
  obtain ⟨b,N,b₁,G⟩ := fixed_spacing b₀ t e
  obtain ⟨d,d₀,H⟩ := preserve_many b₀ t e (m*N) (div_pos h J) ((div_lt_one J).mpr u)
  have U := revisit_flat L s f b₀ t e w
  have X := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0:ℂ) r)).mp (U.mono (closedBall_subset_ball y))
  filter_upwards [w _ (lt_min b₁ d₀),Metric.tendstoUniformlyOn_iff.mp X _ d₀]
    with v l z n W
  have S := proximity_pos s.exceptional_mem.2 (κ₀ v)
  have K := G s l.1 l.2 (lt_min b₁ d₀) (min_le_left ..)
  have F : Schottky.clear c (r*proximity c (κ₀ v)) (κ₀ v+1) :=
    fun x o ↦ gap_clear c (κ₀ v) _
      (ball_subset_ball (mul_le_of_le_one_left S.le y.le) o)
  have E := H s l.1 l.2 (min_le_right ..) (mul_pos J S) F (by
    intro x o
    have T : x ∈ sphere c (dist x c / proximity c (κ₀ v) * proximity c (κ₀ v)) := by
      rw [mem_sphere,div_mul_cancel₀ _ S.ne']
    obtain ⟨b',V,B''⟩ := scale_sphere s T
    have B' : b' ∈ closedBall (0:ℂ) r := by
      rw [mem_closedBall,mem_sphere.mp V,div_le_iff₀ S]
      exact (mem_ball.mp o).le
    rw [← B'',dist_comm]
    exact (z _ B').le)
  rw [← mul_assoc,div_mul_cancel₀ _ J.ne'] at E
  apply (distance_lower E).trans
  apply proximity_mono c
  rw [Nat.mul_assoc]
  exact W.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
