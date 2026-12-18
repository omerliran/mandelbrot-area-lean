module

public import MandelbrotArea.QuadTrackPatch
public import MandelbrotArea.QuadTrackRadius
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
# A bounded moment of the earlier visits gives exact period disks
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
/-- A sufficiently deep return with a bounded terminal derivative and a bounded
positive moment of the earlier visits gives a disk of the exact return period. -/
public theorem exact_period (a : 1 ≤ A) (m : 0 < B) (w : 0 < η) (j : η ≤ 1/2) :
    ∃ L D : ℝ, 6000 ≤ L ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L → reserve c n (4*η) ≤ B →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨ρ,t,v,k⟩ := choose_radius a
  obtain ⟨L,l,h⟩ := nonattracting a m w j t v
  refine ⟨L,(2+8/(1-ρ)^2)^2,l,by positivity,?_⟩
  intro c n s u p d b
  obtain ⟨g,r⟩ := h s u p d b
  obtain ⟨f,x,H,e,i,y,z,o,q⟩ := patch s r t v p k
  refine ⟨H,o,?_⟩
  have a₀ := score_bound e i (y.trans_lt v) q
  rwa [z,y] at a₀

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ A) (m : 0 < B)
    (w : 0 < η) (j : η ≤ 1/2)
    (h : ∀ L : ℝ, 6000 ≤ L → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ A ∧ Contacts.Deep c n L ∧ reserve c n (4*η) ≤ B) :
    Ample c := by
  obtain ⟨L,D,l,d,k⟩ := exact_period a m w j
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨e,i,r⟩,u,f⟩ := ((h L l).and_eventually ((eventually_gt_atTop 0).and y)).exists
  obtain ⟨H,b,q⟩ := k s u e i r
  have g := f H q
  omega

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
