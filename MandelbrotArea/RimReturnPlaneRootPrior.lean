module

public import MandelbrotArea.RimReturnPlaneRootContact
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
# Strictly earlier preimages at central contacts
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

/-- A contact extending to the prescribed distance has an omitted
preimage strictly before the target time. The estimate works even
when the central disk itself is the target. -/
public theorem earlier_general (a : 0 < δ) (A : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ {c x u : ℂ} {n : ℕ} {R : ℝ} {S : Set ℂ},
      c ∉ attracting → 0 < R → R ≤ d*‖u‖ →
      IsPreconnected S → c ∈ S → x ∈ S → δ*‖u‖^2 ≤ dist x c →
      MapsTo ((quad c)^[n]) S (ball 0 R) →
      ∃ j, j < n ∧ ∃ p, (quad c)^[j] p = 0 ∧ A*dist p c < ‖u‖^2 := by
  let C := max 1 A
  have b : 0 < C := one_pos.trans_le (le_max_left ..)
  have y := one_pos.trans_le scale_one
  let d := Real.sqrt (min (δ/16384) (1/(1024*C*scaleCost)))
  have v : 0 < d := Real.sqrt_pos.mpr (lt_min (by positivity) (by positivity))
  have e : 16384*d^2 ≤ δ ∧ 1024*C*scaleCost*d^2 ≤ 1 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    exact ⟨(le_div_iff₀' (by norm_num)).mp (min_le_left ..),
      (le_div_iff₀' (by positivity)).mp (min_le_right ..)⟩
  refine ⟨d,v,?_⟩
  intro c x u n R S s R₀ r U q m D W
  have z := pow_le_pow_left₀ R₀.le r 2
  rw [mul_pow] at z
  obtain ⟨i,l,E⟩ : ∃ i < n, ‖critical i c‖ < 32*R := by
    by_contra! H
    have X := contact s R₀ U q m W H
    linarith only [X,D,z,mul_le_mul_of_nonneg_right e.1 (sq_nonneg ‖u‖)]
  obtain ⟨w,⟨j,f,g⟩,P⟩ := first_root s i
  have Q : C*dist w c < ‖u‖^2 := by
    have M := pow_lt_pow_left₀ E (norm_nonneg _) (by decide : 2 ≠ 0)
    linarith only [mul_le_mul_of_nonneg_left P b.le,
      mul_lt_mul_of_pos_left M (mul_pos b y),
      mul_le_mul_of_nonneg_left z (mul_pos b y).le,
      mul_le_mul_of_nonneg_right e.2 (sq_nonneg ‖u‖)]
  exact ⟨j,f.trans_lt l,w,g,(mul_le_mul_of_nonneg_right (le_max_right ..)
    dist_nonneg).trans_lt Q⟩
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
