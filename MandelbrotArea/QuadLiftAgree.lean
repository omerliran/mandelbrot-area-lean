module

public import MandelbrotArea.QuadLiftSheet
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
# Compatibility of analytically continued local inverses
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
public lemma Sheet.agree (p : 0 < r) (h : Sheet F U x r f) (b : Sheet F U a r g)
    (y : F a ∈ ball (F x) r) (l : ∀ᶠ t in 𝓝 a, f (F t) = t) :
    EqOn f g (ball (F x) r ∩ ball (F a) r) := by
  have m : F a ∈ ball (F a) r := mem_ball_self p
  have v := (b.analytic _ m).continuousAt
  have e : Tendsto g (𝓝 (F a)) (𝓝 a) := by simpa only [ContinuousAt,b.left.self_of_nhds] using v
  refine (h.analytic.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (b.analytic.mono inter_subset_right)
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected ⟨y,m⟩ ?_
  filter_upwards [e.eventually l,ball_mem_nhds (F a) p] with z u hz
  rwa [b.right z hz] at u

/-- A family of arbitrary choices of inverse branches can be evaluated along
a continuous map into the anchor set. -/
public lemma follow (p : 0 < r) (G : ℂ → ℂ → ℂ)
    (s : ∀ a ∈ S, Sheet F U a r (G a)) (k : ℂ → ℂ)
    (v : ContinuousAt k z) (j : ∀ᶠ w in 𝓝 z, k w ∈ S)
    (q : ∀ᶠ w in 𝓝 z, w ∈ ball (F (k w)) r) (d : ContinuousAt F (k z)) :
    AnalyticAt ℂ (fun w ↦ G (k w) w) z := by
  have h := s _ j.self_of_nhds
  have m := q.self_of_nhds
  refine (h.analytic _ m).congr ?_
  have b : ∀ᶠ w in 𝓝 z, F (k w) ∈ ball (F (k z)) r :=
    (d.comp v) (ball_mem_nhds _ p)
  filter_upwards [b,j,q,isOpen_ball.eventually_mem m,v.eventually
    (eventually_eventually_nhds.mpr h.left)] with w y u a t e
  exact h.agree p (s _ u) y e ⟨t,a⟩

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
