module

public import MandelbrotArea.RimReturnPlaneFlatSimultaneous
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
# Logarithmic loss at arbitrary visits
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

public lemma log_cap (a : 0 < s) (t : 1 ≤ K) (p : 0 < θ) :
    FlightCut.cap (s/K) θ =
      FlightCut.cap s 1 + 8*π*Real.log K + 2*π*Real.log (1/θ) := by
  have v := one_pos.trans_le t
  rw [FlightCut.cap,FlightCut.cap,mul_one,
    show 4/(s/K) = 4/s*K by field_simp,
    show 40/((s/K)^2*θ) = (40/s^2*K^2)*(1/θ) by field_simp,
    Real.log_mul (by positivity : (4:ℝ)/s ≠ 0) v.ne',
    Real.log_mul (by positivity : 40/s^2*K^2 ≠ 0) (by positivity),
    Real.log_mul (by positivity : (40:ℝ)/s^2 ≠ 0) (by positivity),
    Real.log_pow]
  push_cast
  ring

public lemma affine_bound (u : 0 < μ) (v : 0 ≤ R)
    (w : 0 < s) (y : 1 ≤ A) (C D : ℝ) :
    ∃ P : ℝ, 0 < P ∧ ∀ {K θ : ℝ}, 1 ≤ K → 0 < θ → θ ≤ 1 →
      2*(R*(132*π*Real.log (40*A*K))+2*C) ≤ μ*P*(1+Real.log K) ∧
      2*(R*max 1 (FlightCut.cap (s/K) θ)+D) ≤ μ*P*(1+Real.log K+Real.log (1/θ)) := by
  let U := 2*(R*(132*π*Real.log (40*A))+2*C)
  let W := 2*(R*max 1 (FlightCut.cap s 1)+D)
  let P := max (max U W) (1+264*π*R)
  have p : 1+264*π*R ≤ P := le_max_right ..
  have g : 0 < P := lt_of_lt_of_le (by positivity) p
  refine ⟨P/μ,by positivity,?_⟩
  intro K θ t a h
  have j := one_pos.trans_le y
  have u₀ := one_pos.trans_le t
  have k := Real.log_nonneg t
  have f := Real.log_nonneg (show 1 ≤ 1/θ by rwa [le_div_iff₀ a,one_mul])
  have z := Real.pi_pos
  rw [mul_div_cancel₀ _ u.ne']
  constructor
  · have Z : U ≤ P := (le_max_left ..).trans (le_max_left ..)
    rw [Real.log_mul (by positivity) u₀.ne']
    unfold U at Z
    linarith only [Z,k,mul_le_mul_of_nonneg_right p k]
  have Q : W ≤ P := (le_max_right ..).trans (le_max_left ..)
  have L : max 1 (FlightCut.cap (s/K) θ) ≤ max 1 (FlightCut.cap s 1) +
      8*π*Real.log K + 2*π*Real.log (1/θ) := by
    rw [log_cap w t a]
    apply max_le
    · linarith only [le_max_left (1:ℝ) (FlightCut.cap s 1),
        mul_nonneg z.le k,mul_nonneg z.le f]
    exact add_le_add_left (add_le_add_left (le_max_right ..) _) _
  unfold W at Q
  linarith only [Q,mul_le_mul_of_nonneg_right p k,mul_le_mul_of_nonneg_right p f,
    mul_le_mul_of_nonneg_left L v,mul_nonneg (mul_nonneg z.le v) k,
    mul_nonneg (mul_nonneg z.le v) f,k,f]

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
