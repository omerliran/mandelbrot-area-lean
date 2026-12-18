module

public import MandelbrotArea.QuadWindowGain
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
# Arbitrarily large parameter windows and large nearest-center gains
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
open Contacts

/-- The prescribed gap can be arbitrarily large. Only the required depth
changes, while the bound relative to the new center remains uniform. -/
public theorem isolate (a : 1 ≤ A) (m : 0 < B) (w : 0 < η) (j : η ≤ 1/2)
    (t : 0 < T) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L → reserve c n (4*η) ≤ B →
      T < gain c n ∧ period (closest c n) = n+1 ∧
      proximity c n * jac (closest c n) ≤ 2*‖dyn c (n+1)‖ ∧
      ∃ r : ℝ, Shape.Window (closest c n) r ∧ T ≤ r * jac (closest c n) := by
  let R := 4*(T+2)*A+16*T+1
  have d := one_pos.trans_le a
  have f : 4*(T+2)*A < R := by unfold R; linarith only [t]
  have o : 8*A < R := by linarith only [f,mul_pos t d]
  have y : 16*T ≤ R := by
    unfold R
    linarith only [show 0 < 4*(T+2)*A by positivity]
  have r : 0 < R := by linarith only [o,d]
  obtain ⟨L,l,z⟩ := full a m w j (show A < R by linarith only [o,d])
  refine ⟨L,l,?_⟩
  intro c n s b u e v
  obtain ⟨H,g,p,k,q⟩ := z s b u e v
  have i := bounds p k q (by linarith only [o,model_size u])
  obtain ⟨h,G⟩ := candidate s b p t r k
    (i.trans (mul_le_mul_of_nonneg_left u two_pos.le)) f
  unfold proximity
  rw [h]
  refine ⟨G,p,i,R/(16*jac H),window p r k,?_⟩
  have := jac_pos H
  field_simp
  linarith only [y]

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
