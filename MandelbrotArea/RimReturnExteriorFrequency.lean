module

public import MandelbrotArea.RimReturnExteriorGrowth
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
# Coverage from counts of returns with possibly unbounded derivatives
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

variable {Λ : ℝ → ℝ}

/-- A finite count criterion. Neither monotonicity nor coherence of the
sets of return times is needed. -/
public theorem Depth.frequency (h : Depth Λ) (s : c ∉ attracting) (p : 0 < K)
    (w : ∀ᶠ N : ℕ in atTop, ∃ I : Finset ℕ, I.card = N ∧
      ∀ n ∈ I, 0 < n ∧ ‖dyn c (n+1)‖^2 ≤ K*N ∧
        Contacts.Deep c n (Λ ‖dyn c (n+1)‖)) : Ample c := by
  classical
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [w] with N hN
  obtain ⟨I,d,b⟩ := hN
  have m (i : ℕ) (hi : i ∈ I) := h.mark s (b i hi).1 (b i hi).2.2
  have u : InjOn (closest c) I := by
    intro i hi j hj e
    have := (m i hi).1.symm.trans
      ((congrArg period e).trans (m j hj).1)
    exact Nat.succ.inj this
  refine ⟨I.image (closest c), (Finset.card_image_of_injOn u).trans d,?_⟩
  intro H hH
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hH
  have k := (m i hi).2.1.trans
    (mul_le_mul_of_nonneg_left (b i hi).2.1 (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_assoc] at k
  refine (mul_le_mul_of_nonneg_left (center_estimate (closest c i)).2
    (sq_nonneg _)).trans ?_
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right k measureReal_nonneg

/-- In particular square-root derivative growth in the index of a selected
subsequence suffices when its returns meet the depth requirement. -/
public theorem Depth.sequence (h : Depth Λ) (s : c ∉ attracting) (p : 0 < K)
    {n : ℕ → ℕ} (f : Injective n) (t : ∀ j, 0 < n j)
    (u : ∀ j, ‖dyn c (n j + 1)‖^2 ≤ K*((j:ℝ)+1))
    (w : ∀ j, Contacts.Deep c (n j) (Λ ‖dyn c (n j+1)‖)) : Ample c := by
  apply h.frequency s p
  refine Eventually.of_forall fun N ↦ ⟨(Finset.range N).image n,?_,?_⟩
  · rw [Finset.card_image_of_injective _ f,Finset.card_range]
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  have l : (j:ℝ)+1 ≤ N := by exact_mod_cast Finset.mem_range.mp hj
  exact ⟨t j,(u j).trans (mul_le_mul_of_nonneg_left l p.le),w j⟩

end Free

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
