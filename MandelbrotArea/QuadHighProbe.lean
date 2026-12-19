module

public import MandelbrotArea.QuadHighBudget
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
# Transfer tests for the earlier logarithmic derivatives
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
namespace High
variable {α η ρ : ℝ}
@[expose] public def Probe (c : ℂ) (n i N : ℕ) (M : ℂ) (R K : ℝ) : Prop :=
  ∃ (F H : ℂ → ℂ) (a v : ℂ), Budget c M F (rateCap N*stretch c n i) ∧
    View (critical n c) M F H a v R ∧
    ‖a‖ ≤ 448*K ∧ ‖v‖ ≤ 448*K ∧ ‖corrected (critical n c) M H‖ ≤ 448*K ∧
    Fits H N R (2*cost K N*energy c n (N+1))

public theorem probe_prefix (g : Chain c n b) (v : Chain c i b') (l : i < n)
    (k : Scale c n ‖critical n c‖ K) (a : K ≤ R)
    (h : Contacts.Deep c n (6000*R)) (w : energy c n (N+1) ≤ 1) :
    Probe c n i N (mass b' i) R K := by
  obtain ⟨D,q⟩ := tube g k a h
  have p := k.one.trans a
  have m := regular_point g.regular le_rfl
  obtain ⟨r,y⟩ := chart m (K:=1) le_rfl (weaker h (by linarith only [p]))
  rw [one_mul] at y
  have e := weaker h (show 40 ≤ 6000*R by linarith only [p])
  refine ⟨_,_,_,_,prefix_budget v q l e w,Prefix.view v q l.le (weaker h (by linarith only [p])),
    by rw [norm_one]; linarith only [k.one],?_,?_,?_⟩
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (regular_point v.regular le_rfl))]
    linarith only [e i l,mul_le_mul_of_nonneg_right k.one (norm_nonneg (critical i c)),
      norm_nonneg (critical n c)]
  · exact (Prefix.center g y l.le v).trans (by linarith only [k.upper,k.one])
  apply (prefix_fit g y k v l.le (weaker h (by linarith only [p])) N).mono le_rfl
  have u := one_pos.trans_le k.one
  have d := positive c n (N+1)
  linarith only [show 0 ≤ cost K N*energy c n (N+1) by unfold cost; positivity]

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
