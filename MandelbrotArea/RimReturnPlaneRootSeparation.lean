module

public import MandelbrotArea.RimReturnPlaneRootInflate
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
# Quadratic separation of critical visits and all precritical points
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- A common separation from all precritical points, in units of
the inverse square of their landing derivative.  The depth and
visit time can each span the entire shallow interval. -/
public theorem separation (b : 1 ≤ B) (t : 1 ≤ T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x : ℂ} {k m i j : ℕ} {L : ℝ},
      InfiniteReturns c → WideFlat.Shield c m ‖critical k c‖ B →
      i ≤ m → j ≤ m+1 → ‖critical i c‖ ≤ T*‖critical k c‖ →
      (quad c)^[j] x = 0 → 1 ≤ L → ‖mulAt c x j‖ ≤ L →
      δ*‖critical k c‖ ≤ L^2*dist (critical i c) x := by
  obtain ⟨a,A,F⟩ := extension b t (by norm_num : (0:ℝ) < 16) 2
  have p := one_pos.trans_le b
  have v := one_pos.trans_le scale_one
  let d := min (Real.sqrt (1/(B*scaleCost))) a
  have d₀ : 0 < d := lt_min (by positivity) A
  refine ⟨d/8,by positivity,?_⟩
  intro c x k m i j L s h I J Q w y e
  have l := one_pos.trans_le y
  have u := norm_pos_iff.mpr (s.no_center k)
  let R := d*‖critical k c‖/L
  have r : 0 < R := div_pos (mul_pos d₀ u) l
  have g (n) (z : n < j) : R ≤ ‖critical n c‖ := by
    apply (div_le_self (mul_pos d₀ u).le y).trans
    exact (mul_le_mul_of_nonneg_right (min_le_left ..) u.le).trans (floor s p h (by omega))
  by_contra! D
  have z : 8*L*dist (critical i c) x < R := by
    unfold R
    rw [lt_div_iff₀ l]
    linarith only [D]
  obtain ⟨H,E⟩ := inflate w e r g z
  rw [critical_eq i,← iterate_add_apply,← critical_eq] at H
  have C := F y s h I (by omega : j+i+1 ≤ 2*(m+1)) Q E
  have W := mul_le_mul_of_nonneg_right (show d ≤ a from min_le_right ..) u.le
  have V := (lt_div_iff₀ l).mp (H.trans (half_lt_self r))
  linarith only [C,W,V]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
