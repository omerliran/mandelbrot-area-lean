module

public import MandelbrotArea.RimReturnPlaneSeparatorPortion
public import MandelbrotArea.RimReturnGapSweepSplit
public import MandelbrotArea.PeriodicWindow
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
# A derivative floor from a relative comparison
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

/-- A relative comparison of full orbit derivatives suffices.
They can both converge to zero. -/
public lemma fraction_floor (s : InfiniteReturns c) (l : m+1+i = k)
    (a : 1 ≤ A) (h : ‖critical k c‖ ≤ A*‖critical i c‖)
    (d : δ*‖dyn c (i+1)‖ ≤ ‖dyn c (k+1)‖) :
    δ/A ≤ ‖deriv ((quad c)^[m+1]) (critical i c)‖ := by
  have J := dyn_add c i (m+1)
  rw [l] at J
  rw [Rescaling.critical_step c k,J,norm_mul] at d
  have x := norm_pos_iff.mpr (no_short_of_out s.exceptional_mem.2 (i+1)).nonzero
  apply (div_le_iff₀ (one_pos.trans_le a)).mpr
  apply le_of_mul_le_mul_right _ x
  rw [Rescaling.critical_step] at d ⊢
  linarith only [d,mul_le_mul_of_nonneg_right h (mul_nonneg
    (norm_nonneg (deriv ((quad c)^[m+1]) (critical i c))) (norm_nonneg (dyn c i)))]

public lemma hit_size (H : ContactsAtScale.Hit c k m R g v) (l : i+1 = k-m)
    (p : 0 < δ) (o : δ ≤ 1-‖v‖) :
    g 0 = quad c (critical i c) ∧ ‖critical i c‖^2*δ^2 ≤ ‖deriv g 0‖ := by
  have k₀ : g 0 = quad c (critical i c) := by
    rw [H.base,← l,critical_eq,iterate_succ_apply',critical_eq]
  refine ⟨k₀,?_⟩
  have U := mem_ball_zero_iff.mp H.inside
  have V := Univalent.growth H.chart.ana H.chart.inj U
  rw [H.reaches,k₀,quad,norm_sub_rev,add_sub_cancel_right,norm_pow,
    le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr U))] at V
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le o 2) (sq_nonneg _)).trans
    (V.trans (mul_le_of_le_one_right (norm_nonneg _) U.le))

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
