module

public import MandelbrotArea.RimReturnExteriorIsolate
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
# Variable terminal derivatives at deep returns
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

/-- The required depth grows monotonically with the terminal derivative.
The same function works at every non-attracting parameter. -/
public structure Depth (Λ : ℝ → ℝ) : Prop where
  mono : Monotone Λ
  lower (A : ℝ) : 6000 ≤ Λ A
  mark {c : ℂ} {n : ℕ} : c ∉ attracting → 0 < n →
    Contacts.Deep c n (Λ ‖dyn c (n+1)‖) →
    period (closest c n) = n+1 ∧ score c (closest c n) ≤ 4*‖dyn c (n+1)‖^2 ∧
    ‖dyn c (n+1)‖ < gain c n ∧
    ∃ r : ℝ, Shape.Window (closest c n) r ∧ ‖dyn c (n+1)‖ ≤ r * jac (closest c n)

/-- No growth restriction is placed on individual derivatives. -/
public theorem depth : ∃ Λ : ℝ → ℝ, Depth Λ := by
  have a (i : ℕ) : 1 ≤ (i:ℝ)+1 := by simp
  choose L q z using fun i : ℕ ↦ isolate (a i) (one_pos.trans_le (a i))
  let Λ (A : ℝ) := (Finset.Iic ⌈A⌉₊).sup' (Finset.nonempty_Iic) L
  have b (A : ℝ) : L ⌈A⌉₊ ≤ Λ A := Finset.le_sup' L (Finset.mem_Iic.mpr le_rfl)
  refine ⟨Λ,?_,fun A ↦ (q _).trans (b A),?_⟩
  · intro x y e
    refine Finset.sup'_le _ _ ?_
    exact fun i hi ↦ Finset.le_sup' L (Finset.mem_Iic.mpr
      ((Finset.mem_Iic.mp hi).trans (Nat.ceil_mono e)))
  intro c n s t h
  let E := ‖dyn c (n+1)‖
  have l : E ≤ (⌈E⌉₊:ℝ)+1 := (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨y,m,p,r,o,d⟩ := z ⌈E⌉₊ s t l (weaker h (b E))
  refine ⟨m,?_,l.trans_lt y,r,o,l.trans d⟩
  change (proximity c n * jac (closest c n))^2 ≤ _
  have u : 0 ≤ proximity c n * jac (closest c n) :=
    mul_nonneg dist_nonneg (jac_pos _).le
  exact (pow_le_pow_left₀ u p 2).trans_eq (by ring)

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
