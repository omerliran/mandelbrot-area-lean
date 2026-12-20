module

public import MandelbrotArea.RimReturnPlaneSeparatorInverseCost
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
# Localizing obstructions to the terminal position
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- Only weak visits close to the target can obstruct this branch. -/
public theorem inverse_near (b : 1 ≤ B) (t : 1 ≤ T) (z : 0 < θ) (v₀ : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B →
      i < j → j ≤ k+1 → ‖critical j c‖ ≤ T*‖critical k c‖ →
      (∀ m < j-i, dist (critical m c) (critical j c) ≤ ε*‖critical k c‖ → θ ≤ ‖dyn c (m+1)‖) →
      Backward.Inverse c (critical j c) (critical i c) (j-i) (d*‖critical k c‖) := by
  obtain ⟨α,o,a,F⟩ := Extension.base b
  have u := one_pos.trans_le t
  let d := min (min 1 ε) (θ*α^2/(128*(T+1)))
  have p : 0 < d := by unfold d;positivity
  have l : d ≤ 1 := (min_le_left ..).trans (min_le_left ..)
  have e : d ≤ ε := (min_le_left ..).trans (min_le_right ..)
  have v : d*(128*(T+1)) ≤ θ*α^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨d,p,l,?_⟩
  intro c k i j s y J K₀ W H
  have R := norm_pos_iff.mpr (s.no_center k)
  by_contra h
  obtain ⟨m,M₀,D,U⟩ := blocked_orbit (F s.exceptional_mem.2 y) (mul_pos p R) K₀ J h
  have L := H _ M₀ (D.le.trans (mul_le_mul_of_nonneg_right e R.le))
  rw [dist_eq_norm] at D
  have X : ‖critical m c‖ ≤ (T+1)*‖critical k c‖ := by
    linarith only [D,W,norm_sub_norm_le (critical m c) (critical j c),
      mul_le_mul_of_nonneg_right l R.le]
  rw [critical_step] at L
  apply (mul_lt_mul_of_pos_left U (show 0 < 2*(T+1) by positivity)).not_ge
  linarith only [mul_le_mul_of_nonneg_right v R.le,
    mul_le_mul_of_nonneg_right L (show 0 ≤ α^2*‖critical k c‖ by positivity),
    mul_le_mul_of_nonneg_right X
      (show 0 ≤ 2*α^2*‖critical k c‖*‖dyn c m‖ by positivity)]

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
