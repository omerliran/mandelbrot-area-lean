module

public import MandelbrotArea.RimReturnPlaneDuoClear
public import MandelbrotArea.RimReturnPlaneDuoDeep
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
# Uniform disk radius through any prescribed number of lags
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

public theorem lag_clear (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ L : ℝ, 1 < L ∧ ∀ {c : ℂ} {k i j m : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → L^(m+1)*ε ≤ 1 →
      ClearDisk c (k+m*(j-i)) (‖critical k c‖^2/L^(m+1)) := by
  obtain ⟨A,a,F⟩ := FlightWindow.source b
  have u := one_pos.trans_le t
  have v := one_pos.trans_le a
  let L := max (16*A) ((8*T+1)*(16*T*A)/η)
  have H : 16*A ≤ L := le_max_left _ _
  have J : 1 < L := by linarith only [H,a]
  have p := zero_lt_one.trans J
  have U : (8*T+1)*(1/L) ≤ η/(16*T*A) := by
    have Y : (8*T+1)*(16*T*A)/η ≤ L := le_max_right _ _
    rw [div_le_iff₀ e] at Y
    field_simp
    linarith only [Y]
  refine ⟨L,J,?_⟩
  intro c k i j m ε s y z h
  have Ω := F s y (norm_nonneg _)
  have P := norm_pos_iff.mpr (s.no_center k)
  have W : 1/L ≤ 1 := (div_le_one p).mpr J.le
  have Y : ε ≤ (1/L)^m/16 := by
    rw [one_div_pow,← div_mul_eq_div_div,le_div_iff₀ (by positivity : 0 < L^m*16)]
    rw [pow_succ,mul_comm _ ε,← mul_assoc] at h
    have l : 0 ≤ ε := dist_nonneg.trans z.gap
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (show 16 ≤ L by linarith only [a,H])
      (by positivity : 0 ≤ ε*L^m)).trans h
  apply (extra_disks Ω t z (one_div_pos.mpr p) W U Y).shrink (by positivity)
  rw [one_div_pow,pow_succ]
  field_simp
  rw [pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left H (by positivity)

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
