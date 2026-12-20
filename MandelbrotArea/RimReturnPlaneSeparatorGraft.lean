module

public import MandelbrotArea.RimReturnPlaneSeparatorAlive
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
# Local phase estimates from an inverse branch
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

/-- Uniform local estimates from a pullback meeting the critical value.
The last derivative may be arbitrarily small. -/
public theorem graft (s : InfiniteReturns c)
    (a : 1 ≤ A) (t : 1 ≤ L) (p : 0 < δ)
    (h : Shielded c k B)
    (H : ContactsAtScale.Hit c k m R g v) (l : i+1 = k-m)
    (o : δ ≤ 1-‖v‖) (u : ‖critical k c‖ ≤ R) (b : R ≤ L*‖critical k c‖)
    (j : ‖critical k c‖ ≤ A*‖critical i c‖) :
    Portion c k i m B (max (L+1) (32*L/δ^2))
      (min (min 1 (1/(128*L)*δ^2/192)/A) (δ^2/(256*L)/A)) := by
  let d := min 1 (1/(128*L)*δ^2/192)
  have q := one_pos.trans_le a
  have r := one_pos.trans_le t
  have y : 0 < d := by unfold d; positivity
  have P := H.prior
  have I : m+1+i = k := by omega
  have M : min (d/A) (δ^2/(256*L)/A)*‖critical k c‖ ≤ d*‖critical i c‖ := by
    apply (mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg _)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ q]
    linarith only [mul_le_mul_of_nonneg_left j y.le]
  obtain ⟨U,V⟩ := Sweep.transfer s.exceptional_mem.2 H l u p o
  refine ⟨I,h,?_,?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos p)]
    linarith only [V,b]
  · intro j e z w
    exact M.trans (le_of_not_gt fun D ↦
      (alive s H l p o t b D).2 j e w)
  · intro z e
    apply (alive (z:=critical i c+critical k c*z) s H l p o t b ?_).1
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,mul_comm]
    exact (mul_lt_mul_of_pos_right e (norm_pos_iff.mpr (s.no_center _))).trans_le M
  apply (min_le_right ..).trans
  apply fraction_floor s I a j
  rw [Rescaling.critical_step c k,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [U,mul_le_mul_of_nonneg_right b (norm_nonneg (dyn c k))]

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
