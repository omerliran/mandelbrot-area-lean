module

public import MandelbrotArea.QuadRatioEven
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
# Relative control of the logarithmic derivative of every earlier orbit ratio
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
namespace Ratio
open Punctures Prefix
public theorem partner (g : Chain c n b) (l : i < n)
    (k : Scale c n ‖critical n c‖ K) (a : K ≤ R)
    (h : Contacts.Deep c n (6000*R)) :
    Partner c n (velocity c i - velocity c n) R (448*K) (66*π*stretch c n i) := by
  have p := k.one.trans a
  have m := regular_point g.regular le_rfl
  obtain ⟨r,y⟩ := chart m (K:=1) le_rfl (weaker h (by linarith only [p]))
  rw [one_mul] at y
  have e := weaker h (show 40 ≤ 6000*R by linarith only [p])
  have d := weaker h (show R ≤ 6000*R by linarith only [p])
  have t := (view g l.le d).subtract (view g le_rfl d) 1
  simp only [one_mul,sub_zero,div_self m] at t
  refine ⟨_,_,_,_,budget g l.le e l,t,?_,?_,?_,?_⟩
  · rw [norm_zero]; linarith only [k.one]
  · apply (norm_sub_le _ _).trans
    have j : ‖critical n c/critical i c‖ ≤ 1 := by
      rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (regular_point g.regular l.le))]
      linarith only [e i l,norm_nonneg (critical n c)]
    rw [norm_one]
    linarith only [k.one,j]
  · have u := norm_sub_le (corrected (critical n c) (velocity c i) (part c n i))
      (corrected (critical n c) (velocity c n) (part c n n))
    have v := u.trans (add_le_add (center g l.le y) (center g le_rfl y))
    unfold corrected at *
    convert v.trans (show 8*‖model n c‖ + 8*‖model n c‖ ≤ 448*K by
      linarith only [k.upper,k.one]) using 2
    ring
  intro z j
  have v := (norm_sub_le _ _).trans (add_le_add (even g l.le p h j) (even g le_rfl p h j))
  have e₀ : symmetric (fun x ↦ part c n i x - part c n n x) z -
      (part c n i 0 - part c n n 0) =
      (symmetric (part c n i) z - part c n i 0) - (symmetric (part c n n) z - part c n n 0) := by
    unfold symmetric
    ring
  rw [e₀]
  refine v.trans ?_
  linarith only [mul_le_mul_of_nonneg_right
    (show 32*‖model n c‖ ≤ 448*K by linarith only [k.upper,k.one])
    (mul_nonneg (sq_nonneg ‖z‖) (Weight.nonnegative c n))]

public theorem ratios (k : 1 ≤ K) (e : 0 < ε) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
    ∀ {c : ℂ} {n i : ℕ}, ‖c‖ ≤ 2 → Scale c n ‖critical n c‖ K → i < n →
      Contacts.Deep c n L → C * Weight.energy c n ≤ 1 →
      ‖velocity c i - velocity c n‖ ≤ ε*stretch c n i*‖rate c n‖ := by
  obtain ⟨R,L,C,j,p,y,q⟩ := Prefix.control k e
  refine ⟨L,C,by linarith only [k,j,p],y,?_⟩
  intro c n i c₀ t l d w
  obtain ⟨b,g⟩ := Prefix.chain t
  exact q c₀ t l d w (partner g l t j (weaker d p))

end Ratio

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
