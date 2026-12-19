module

public import MandelbrotArea.RimReturnExteriorFull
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
# Isolation of the exact center at every sufficiently deep bounded return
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

namespace Free
open Lift (Sheet Disk change state_ne stretch_ge scale)
open Lift.Window (available absolute from_sheet steps Tiny inside aperture inner_disk
  disk_same extend_center tiny radius same candidate window)

open Contacts

/-- The prescribed gap can be arbitrarily large. Only the required depth
changes, while the bound relative to the new center remains uniform. -/
public theorem isolate (a : 1 ≤ A)
    (t : 0 < T) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L →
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
  obtain ⟨L,l,z⟩ := full a (show A < R by linarith only [o,d])
  refine ⟨L,l,?_⟩
  intro c n s b u e
  obtain ⟨H,g,p,k,q⟩ := z s b u e
  have i := Lift.Window.bounds p k q (by linarith only [o,model_size u])
  obtain ⟨h,G⟩ := candidate s b p t r k
    (i.trans (mul_le_mul_of_nonneg_left u two_pos.le)) f
  unfold proximity
  rw [h]
  refine ⟨G,p,i,R/(16*jac H),Lift.Window.window p r k,?_⟩
  have := jac_pos H
  field_simp
  linarith only [y]

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
