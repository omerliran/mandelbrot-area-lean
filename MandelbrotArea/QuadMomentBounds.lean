module

public import MandelbrotArea.QuadMomentControl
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
# A common threshold for regularity and for both velocity comparisons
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
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
public theorem bounds (k : 1 ≤ K) (a : 0 < α) :
    ∃ P : ℝ, 6000 ≤ P ∧ ∀ X : ℝ, 1 ≤ X →
    ∀ {c : ℂ} {n : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
    Contacts.Deep c n (Real.exp (P*X)) → Real.exp (P*X)*Weight.energy c n ≤ 1 →
    Bounds c n (α/X) := by
  obtain ⟨L,C,_,_,q⟩ := Weight.criterion k
  obtain ⟨D,j,h⟩ := control k a
  let P := max (max 6000 D) (max L C)
  have m : 6000 ≤ P := (le_max_left _ _).trans (le_max_left _ _)
  have p : D ≤ P := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨P,m,?_⟩
  intro X x c n n₀ s t w
  have v : P ≤ Real.exp (P*X) := by
    linarith only [le_mul_of_one_le_right (show 0 ≤ P by linarith only [m]) x,
      Real.add_one_le_exp (P*X)]
  have z := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right p (one_pos.trans_le x).le)
  obtain ⟨R,r,b,f⟩ := h X x
  have u := param_bound n₀ (weaker t (by linarith only [m,v]))
  have cost {y : ℝ} (i : y ≤ Real.exp (P*X)) :=
    (mul_le_mul_of_nonneg_right i (Weight.nonnegative c n)).trans w
  have l : max L C ≤ Real.exp (P*X) := (le_max_right _ _).trans v
  have d := weaker t (b.trans z)
  obtain ⟨b',g⟩ := chain s
  refine ⟨fun e ↦ (cost ((le_max_right _ _).trans l)).not_gt
    (q u n₀ (weaker t ((le_max_left _ _).trans l)) s.upper s.lower e),
    weaker t (by linarith only [m,v]),?_,?_⟩
  · intro i e
    obtain ⟨b'',g'⟩ := construct (regular_deriv g.regular (Nat.succ_le_succ e.le))
    rw [rate_eq g']
    exact f u s e (weaker t z) (cost z)
      (Prefix.partner g g' e s r d (by
        simpa only [one_mul] using (cost (y:=1) (by linarith only [m,v]))))
  exact fun _ e ↦ f u s e (weaker t z) (cost z) (Ratio.partner g e s r d)

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
