module

public import MandelbrotArea.RimReturnPlaneSeparatorEarlyBranch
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
# An isolated return at a strict record of the logarithmic derivative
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

/-- A peak of the phase logarithmic derivative. All comparisons
are with the earlier critical values of the same parameter. -/
public structure Peak (c : ℂ) (i : ℕ) (T : ℝ) : Prop where
  positive : 0 < i
  isolated : Gap.Leap c i (T^2)
  small : T^2*‖critical i c‖ ≤ 64
  large : T < ‖dyn c (i+1)‖
  record : ∀ j < i, T*‖critical i c‖*‖dyn c j‖ < ‖critical j c‖*‖dyn c i‖

public lemma log_record (s : InfiniteReturns c)
    (w : Rescaling.Branch c h i T d) (l : j < i) :
    T*‖critical i c‖*‖dyn c j‖ < ‖critical j c‖*‖dyn c i‖ := by
  have t := w.large
  have v := norm_pos_iff.mpr (s.no_center j)
  have z := norm_pos_iff.mpr (s.no_center i)
  have H : 0 < ‖dyn c i‖ := pos_of_mul_pos_right (lt_of_lt_of_le
    (mul_pos (by linarith only [t] : 0 < T) z) w.offset)
    (mul_nonneg (by norm_num) w.positive.le)
  have y := mul_pos v H
  apply lt_of_mul_lt_mul_left _ (by linarith only [t] : 0 ≤ T)
  have m := mul_le_mul_of_nonneg_right w.offset (norm_nonneg (dyn c j))
  have n := mul_le_mul_of_nonneg_right (w.slope_bound l) H.le
  linarith only [mul_le_mul_of_nonneg_left m (by linarith only [t] : 0 ≤ T),
    n,mul_le_mul_of_nonneg_right t y.le,y]

public theorem peak (s : InfiniteReturns c) (l : 0 < i) (r₀ : 0 < r)
    (a : 1 ≤ C) (w : Rescaling.Branch c h i T (T*(2*C*r^2)))
    (u : 4*C*T*r < ‖critical i c‖) :
    Peak c i T ∧ T < r*‖dyn c i‖ ∧ ‖critical i c‖ ≤ 4*C*r^2*‖dyn c i‖ := by
  have t := w.large
  have v : 0 < T := by linarith only [t]
  have H : ‖critical i c‖ ≤ 4*C*r^2*‖dyn c i‖ := by
    apply le_of_mul_le_mul_left _ v
    linarith only [w.offset]
  have D : T < r*‖dyn c i‖ := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*C*r from by
      have := one_pos.trans_le a
      positivity)
    linarith only [H,u]
  have W : T < ‖dyn c (i+1)‖ := by
    rw [Rescaling.critical_step]
    have G : r ≤ 2*‖critical i c‖ := by
      have P := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le a
        (by linarith only [t] : 1 ≤ T)) r₀.le
      linarith only [P,u,r₀]
    exact D.trans_le (mul_le_mul_of_nonneg_right G (norm_nonneg _))
  exact ⟨⟨l,Gap.leap w le_rfl,w.small s.exceptional_mem.1 l,W,fun _ K ↦ log_record s w K⟩,D,H⟩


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
