module

public import MandelbrotArea.QuadWindowSource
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
# Identifying inverse branches on an intersection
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
public lemma local_left (j : z ∈ U) (o : IsOpen U) (a : AnalyticOnNhd ℂ g U)
    (h : ∀ x ∈ U, model n (g x) = x) :
    ∀ᶠ y in 𝓝 (g z), g (model n y) = y := by
  have k : model n ∘ g =ᶠ[𝓝 z] id := eventuallyEq_of_mem (o.mem_nhds j) h
  have d := k.deriv_eq
  rw [deriv_comp z (model_analytic n _).differentiableAt (a _ j).differentiableAt,
    deriv_id] at d
  obtain ⟨f,-,_,b,-⟩ := NeutralCycle.scalar (model_analytic n (g z)) rfl
    (left_ne_zero_of_mul_eq_one d)
  have e : f =ᶠ[𝓝 z] g := by
    filter_upwards [(a _ j).continuousAt.eventually b,o.eventually_mem j] with t u v
    rwa [h _ v] at u
  have w : Tendsto (model n) (𝓝 (g z)) (𝓝 z) := by
    simpa only [ContinuousAt,h z j] using (model_analytic n (g z)).continuousAt
  filter_upwards [w.eventually e,b] with t y v
  exact y.symm.trans v

public lemma same (m : z ∈ ball x r) (b : z ∈ ball y R)
    (a : AnalyticOnNhd ℂ g (ball x r)) (u : AnalyticOnNhd ℂ f (ball y R))
    (v : ∀ t ∈ ball x r, model n (g t) = t)
    (w : ∀ t ∈ ball y R, model n (f t) = t) (e : g z = f z) :
    EqOn g f (ball x r ∩ ball y R) := by
  have l := local_left m isOpen_ball a v
  rw [e] at l
  refine (a.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (u.mono inter_subset_right) ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    ⟨m,b⟩ ?_
  filter_upwards [(u _ b).continuousAt.eventually l,isOpen_ball.eventually_mem b] with t h k
  rwa [w _ k] at h

public lemma disk_same (v : Disk (model n) c r g S) (w : Disk (model n) c R f U)
    (a : ‖z‖ < r) (b : ‖z‖ < R) : g z = f z := by
  have h := (norm_nonneg _).trans_lt a
  have j := (norm_nonneg _).trans_lt b
  exact same (mem_ball_self h) (mem_ball_self j) v.analytic w.analytic v.right w.right
    (v.origin.trans w.origin.symm) ⟨mem_ball_zero_iff.mpr a,mem_ball_zero_iff.mpr b⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
