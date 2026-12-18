module

public import MandelbrotArea.QuadTrackDepth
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
# A weighted inverse derivative bound that persists along the lift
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
/-- Positive slack in the exponent of the radius ratio. -/
@[expose] public def reserve (c : ℂ) (n : ℕ) (α : ℝ) :=
  ∑ i ∈ Finset.range n, Real.exp (α*stretch c n i) * Weight.term c n i

public lemma term (p : Scale c n r K) (l : i < n) :
    Weight.term c n i = Real.exp (-2*stretch c n i - Real.log ‖model i c‖)/2 := by
  have v := norm_pos_iff.mpr p.nz
  have w := norm_pos_iff.mpr (state_regular p l.le)
  have y := norm_pos_iff.mpr (state_ne p l.le)
  have a : Real.exp (stretch c n i) = ‖critical i c‖/‖critical n c‖ :=
    Real.exp_log (div_pos w v)
  rw [Weight.term,dyn_succ,show 2*critical i c * dyn c i = 2*model i c by rw [model]; ring,
    norm_mul,Complex.norm_two,Real.exp_sub,Real.exp_log y,
    show -2*stretch c n i = -(stretch c n i + stretch c n i) by ring,
    Real.exp_neg,Real.exp_add,a]
  field_simp

public lemma term_le (p : Scale c n r K) (q : Scale a n d A) (l : i < n)
    (h : a ∈ box c n η) :
    Weight.term a n i ≤ Real.exp (3*η*stretch c n i) * Weight.term c n i := by
  obtain ⟨x,y⟩ := max_le_iff.mp (h _ l)
  rw [term q l,term p l,← mul_div_assoc,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Real.exp_le_exp]
  linarith only [(abs_le.mp x).1,(abs_le.mp y).1]

public lemma energy_le (p : Scale c n r K) (q : Scale a n d A)
    (h : a ∈ box c n η) : Weight.energy a n ≤ reserve c n (3*η) :=
  Finset.sum_le_sum fun _ m ↦ term_le p q (Finset.mem_range.mp m) h

public lemma margin (e : 0 < η) (v : 0 < B)
    (d : ∀ i < n, C*B/η ≤ stretch c n i) (h : reserve c n (4*η) ≤ B) :
    C*reserve c n (3*η) ≤ 1 := by
  have z : C*B*reserve c n (3*η) ≤ reserve c n (4*η) := by
    unfold reserve
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i m
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold Weight.term; positivity)
    have g := (div_le_iff₀ e).mp (d i (Finset.mem_range.mp m))
    have y : C*B ≤ Real.exp (η*stretch c n i) := by
      linarith only [g,Real.add_one_le_exp (η*stretch c n i)]
    apply (mul_le_mul_of_nonneg_right y (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  apply le_of_mul_le_mul_left _ v
  linarith only [z,h]

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
