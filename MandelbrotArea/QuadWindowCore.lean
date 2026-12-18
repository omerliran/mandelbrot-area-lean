module

public import MandelbrotArea.QuadTrackCoverage
public import MandelbrotArea.SurgeryCircuitPhase
public import MandelbrotArea.LocalCubicRateInner
public import MandelbrotArea.DerivativeCoverage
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
# A common disk in the rescaled return coordinate at every center
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Window
variable {H H' : ↑components}
@[expose] public def core (H : ↑components) (n : ℕ) : ℂ → ℂ :=
  model n ∘ Dirichlet.g H

public lemma relation (n : ℕ) (x : ℂ) : dyn x (n+1) = 2*model n x := by
  rw [dyn_succ,model]
  ring

public lemma index_eq (e : period H = n+1) : Periods.index (central H) = n := by
  rw [Periods.index,central_spec,e,Nat.add_sub_cancel]

public lemma chart_zero (H : ↑components) : Dirichlet.g H 0 = (central H).val :=
  (inverseBranch _).center

public lemma hit (e : period H = n+1) : FirstHit (central H).val n := by
  simpa only [e,Nat.add_sub_cancel] using central_hit H

public lemma core_zero (e : period H = n+1) : core H n 0 = 0 := by
  rw [core,comp_apply,chart_zero,model,(hit e).hit,mul_zero]

public lemma core_analytic (H : ↑components) (n : ℕ) : AnalyticOnNhd ℂ (core H n) disk :=
  fun _ u ↦ (model_analytic _ _).comp ((Surgery.Approach.univalent H).ana _ u)

public lemma core_derivative (e : period H = n+1) : deriv (core H n) 0 = 1/2 := by
  have u : (fun z ↦ dyn z (n+1)) ∘ Dirichlet.g H = fun z ↦ 2*core H n z :=
    funext fun z ↦ relation n _
  have t := congrArg (fun K : ℂ → ℂ ↦ deriv K 0) u
  rw [deriv_comp _ (dyn_analytic _ _).differentiableAt
      ((Surgery.Approach.univalent H).ana _ Charts.center_mem).differentiableAt,
    chart_zero,Sublevel.simple (hit e),
    deriv_const_mul _ ((core_analytic H n _ Charts.center_mem).differentiableAt)] at t
  have w := (inverseBranch (central H)).derivative
  change centerDerivative (central H).val (Periods.index (central H)) * deriv (Dirichlet.g H) 0 = 1 at w
  rw [index_eq e] at w
  rw [w] at t
  linear_combination -t/2

public lemma core_bound (e : period H = n+1) (m : ‖z‖ < 1/2) :
    ‖core H n z‖ < 64 := by
  have t := Surgery.Circuit.inside (central H)
    (mem_ball_zero_iff.mpr (show ‖z‖ < 1 by linarith)) (n+1)
  rw [show Periods.index (central H)+1 = n+1 by rw [index_eq e],Nat.mod_self,show ∀ x : ℂ, dyn x 0 = 1 from fun _ ↦ rfl,norm_one,
    relation,norm_mul,Complex.norm_two] at t
  have b : 1/4 ≤ (1-‖z‖)^2 := by nlinarith only [m,sq_nonneg (1/2-‖z‖)]
  change (1-‖z‖)^2*(2*‖core H n z‖) ≤ 16*1 at t
  linarith only [t,mul_le_mul_of_nonneg_right b (norm_nonneg (core H n z))]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
