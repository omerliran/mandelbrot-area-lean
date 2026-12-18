module

public import MandelbrotArea.RimReturnSecond
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Absolute moments of the signed derivative prefixes
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- Unsigned first and second absolute moments of the prefix sums. -/
@[expose] public def normPrice (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, |price q j t|

@[expose] public def normMoment (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, |price q j t * prefixD q j t|

public lemma abs_mass (s : Shadow t q z) (p : i < q) : |S q i t| ≤ normPrice q i t := by
  rw [mass_sum s p,priceSum,normPrice]
  exact Finset.abs_sum_le_sum_abs _ _

public lemma abs_weighted (q i : ℕ) (t : ℝ) :
    |weightedSum q i t| ≤ normMoment q i t := by
  rw [weightedSum,normMoment]
  exact Finset.abs_sum_le_sum_abs _ _

variable {R : ℝ} {g : ℂ → ℂ}

namespace Protected
variable (h : Protected t q z R g)
include h

public theorem abs_mixed (p : i < q) :
    |mixed q i t| ≤ 12*|D q (q-1) t| * normMoment q i t := by
  rw [mixed,normMoment,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j e
  have a := Finset.mem_range.mp e
  rw [abs_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact (abs_sub _ _).trans (by
    linarith only [h.point (show j < q-1 by omega),h.prefix_bound (a.trans p)])

public theorem abs_correction (p : i < q) :
    |reciprocalSum q i t*weightedSum q i t + mixed q i t| ≤
      20*|D q (q-1) t| * normMoment q i t := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  linarith only [h.abs_mixed p,mul_le_mul (h.prefix_bound p) (abs_weighted q i t)
    (abs_nonneg _) (by positivity)]

end Protected

/-- Absolute weighted moments at the terminal depth. -/
@[expose] public def energy (q i : ℕ) (t : ℝ) :=
  normMoment q i t + |D q i t| * H q i t*normPrice q i t

public lemma energy_eq (q i : ℕ) (t : ℝ) :
    energy q i t = ∑ j ∈ Finset.range i, |Records.reverse q t j| * |prefixD q j t| *
      (|D q i t| * H q i t + |prefixD q j t|) := by
  rw [energy,normMoment,normPrice,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [abs_mul,product_price,abs_mul]
  ring

end Inverse

end
end MandelbrotArea.Rigidity.Segment
