module

public import MandelbrotArea.QuadMomentDepth
public import MandelbrotArea.QuadMomentBranch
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
# Uniform attracting components under an exponential energy condition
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
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
/-- X may depend on n. It suffices to dominate the logarithm of the sum of
the reciprocal spatial derivatives by X². -/
public theorem exponential (a : 1 ≤ A) :
    ∃ Q D : ℝ, 1 ≤ Q ∧ 0 < D ∧
    ∀ {c : ℂ} {n : ℕ} {X : ℝ}, c ∉ attracting → 0 < n → ‖dyn c (n+1)‖ ≤ A →
      3 ≤ X → weights c n ≤ Real.exp (X^2) → Real.exp (Q*X)*Weight.energy c n ≤ 1 →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨ρ,t,v,k⟩ := choose_radius a
  obtain ⟨P,p,h⟩ := branch a t v
  have y : 0 ≤ P := by linarith only [p]
  let Q := 216*A+6*P
  have q : 4*P+7 ≤ Q := by unfold Q; linarith only [a,p]
  refine ⟨Q,(2+8/(1-ρ)^2)^2,by linarith only [q,p],by positivity,?_⟩
  intro c n X s m l x r b
  obtain ⟨g,G⟩ := h X x s m l (exp_depth s a y (le_refl Q) x l b) (slack s y q x r b)
  obtain ⟨f,z,H,e,i,j,z₀,o,f₀⟩ := patch s G t v l k
  refine ⟨H,o,?_⟩
  have d := score_bound e i (j.trans_lt v) f₀
  rwa [z₀,j] at d

public theorem criterion (a : 1 ≤ A) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {c : ℂ}, c ∉ attracting →
    (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ ∃ X : ℝ, 3 ≤ X ∧
      weights c n ≤ Real.exp (X^2) ∧ Real.exp (Q*X)*Weight.energy c n ≤ 1) →
    Ample c := by
  obtain ⟨Q,D,q,d,p⟩ := exponential a
  refine ⟨Q,q,?_⟩
  intro c s h
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨e,X,u,r,b⟩,v,f⟩ := (h.and_eventually ((eventually_gt_atTop 0).and y)).exists
  obtain ⟨H,g,l⟩ := p s v e u r b
  have j := f H l
  omega

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
