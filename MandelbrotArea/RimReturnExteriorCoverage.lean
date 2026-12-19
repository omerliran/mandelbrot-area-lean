module

public import MandelbrotArea.RimReturnExteriorBranch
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
# Coverage at deep returns with no energy hypothesis
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

/-- At bounded terminal derivative, one sufficiently deep return produces an
attracting component of its exact period at uniformly bounded score. -/
public theorem exact_period (a : 1 ≤ A) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨ρ,t,v,k⟩ := Lift.choose_radius a
  obtain ⟨L,l,h⟩ := nonattracting a t v
  refine ⟨L,(2+8/(1-ρ)^2)^2,l,by positivity,?_⟩
  intro c n s u p d
  obtain ⟨g,r⟩ := h s u p d
  obtain ⟨f,x,H,e,i,y,z,o,q⟩ := Lift.patch s r t v p k
  refine ⟨H,o,?_⟩
  have a₀ := Lift.score_bound e i (y.trans_lt v) q
  rwa [z,y] at a₀

public theorem threshold (a : 1 ≤ A) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ}, c ∉ attracting →
      (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧ Contacts.Deep c n L) → Ample c := by
  obtain ⟨L,D,l,d,k⟩ := exact_period a
  refine ⟨L,l,?_⟩
  intro c s h
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨e,i⟩,u,f⟩ := (h.and_eventually ((eventually_gt_atTop 0).and y)).exists
  obtain ⟨H,b,q⟩ := k s u e i
  have g := f H q
  omega

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ A)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ A ∧ Contacts.Deep c n L) :
    Ample c := by
  obtain ⟨L,l,d⟩ := threshold a
  exact d s (h _ l)

public theorem shallow (s : c ∉ attracting) (h : ¬Ample c) (a : 1 ≤ A) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ A → ∃ i < n, ‖critical i c‖ < L*‖critical n c‖ := by
  obtain ⟨L,l,d⟩ := threshold a
  refine ⟨L,l,?_⟩
  filter_upwards [not_frequently.mp (fun t ↦ h (d s t))] with n m v
  by_contra! t
  exact m ⟨v,fun i y ↦ t i y⟩

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
