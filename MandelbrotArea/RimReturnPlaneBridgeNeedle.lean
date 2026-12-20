module

public import MandelbrotArea.RimReturnPlaneBridgeArc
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Logarithmic charts traversing the real interval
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

/-- A logarithmic chart traversing the real unit interval with
arbitrarily small transverse displacement. -/
@[expose] public def needle (M ρ : ℝ) (z : ℂ) :=
  -Complex.log (1-ρ*z) / M

public lemma needle_sheet (p : 0 < M) (a : 0 < ρ) (q : ρ < 1) :
    Univalent.Sheet (needle M ρ) := by
  have J (z : ℂ) (t : z ∈ ball (0:ℂ) 1) : 1-ρ*z ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    rw [Complex.sub_re,Complex.one_re]
    apply sub_pos.mpr
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos a]
    exact (mul_le_of_le_one_right a.le (mem_ball_zero_iff.mp t).le).trans_lt q
  constructor
  · apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro z t
    have H : DifferentiableAt ℂ (fun x : ℂ ↦ 1-ρ*x) z := by fun_prop
    exact (((Complex.differentiableAt_log (J z t)).comp z H).neg.div_const _).differentiableWithinAt
  intro x X y Y e
  have v := neg_injective (div_left_inj' (Complex.ofReal_ne_zero.mpr p.ne') |>.mp e)
  have E := congrArg Complex.exp v
  rw [Complex.exp_log (Complex.slitPlane_ne_zero (J x X)),
    Complex.exp_log (Complex.slitPlane_ne_zero (J y Y))] at E
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.ne') (sub_right_inj.mp E)

public lemma needle_zero (M ρ : ℝ) : needle M ρ 0 = 0 := by simp [needle]

public lemma needle_one (p : 0 < M) (h : 1 - Real.exp (-M) < ρ) :
    1 ∈ needle M ρ '' ball 0 1 := by
  have Q : 0 < 1 - Real.exp (-M) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr p))
  have R := Q.trans h
  let t := (1-Real.exp (-M))/ρ
  have v : 0 < t := div_pos Q R
  refine ⟨(t:ℂ),mem_ball_zero_iff.mpr ?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos v]
    exact (div_lt_one R).mpr h
  have D : 1-ρ*t = Real.exp (-M) := by
    unfold t
    rw [mul_div_cancel₀ _ R.ne',sub_sub_cancel]
  have E := congrArg Complex.ofReal D
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul] at E
  rw [needle,E,← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp,Complex.ofReal_neg,
    neg_neg,div_self (Complex.ofReal_ne_zero.mpr p.ne')]

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
