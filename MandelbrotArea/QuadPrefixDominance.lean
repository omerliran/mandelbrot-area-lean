module

public import MandelbrotArea.QuadPrefixTest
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
# Earlier rescaled return derivatives compared with the final one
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
namespace Prefix
open Punctures
@[expose] public def rate (c : ℂ) (n : ℕ) := deriv (model n) c / model n c
@[expose] public def velocity (c : ℂ) (n : ℕ) := deriv (critical n) c / critical n c

public lemma rate_eq (g : Chain c n b) : rate c n = mass b n := by
  rw [rate,g.variation.deriv,mul_comm,mul_div_cancel_right₀ _ g.model_ne]

public lemma chain (p : Scale c n r K) : ∃ b, Chain c n b := by
  apply construct
  have j : model n c ≠ 0 := by
    intro e
    have k := p.lower
    rw [e,norm_zero,mul_zero] at k
    norm_num at k
  rw [dyn_succ,show 2*critical n c*dyn c n = 2*model n c by rw [model]; ring]
  exact mul_ne_zero two_ne_zero j

public theorem control (k : 1 ≤ K) (e : 0 < ε) :
    ∃ R L C : ℝ, K ≤ R ∧ 6000*R ≤ L ∧ 1 ≤ C ∧
    ∀ {c M : ℂ} {n i : ℕ}, ‖c‖ ≤ 2 → Scale c n ‖critical n c‖ K → i < n →
      Contacts.Deep c n L → C * Weight.energy c n ≤ 1 →
      Partner c n M R (448*K) (66*π*stretch c n i) →
      ‖M‖ ≤ ε*stretch c n i*‖rate c n‖ := by
  have v := one_pos.trans_le k
  obtain ⟨R,C,j,p,q⟩ := dominates k (by positivity : 0 < 448*K) (by positivity : 0 < 66*π) e
  refine ⟨R,max (6000*R) (Real.exp (2*K*(448*K)/ε)),max 1 C,j,
    le_max_left _ _,le_max_left _ _,?_⟩
  intro c M n i c₀ t l d w h
  obtain ⟨b,g⟩ := chain t
  have u := norm_pos_iff.mpr (regular_point g.regular le_rfl)
  have y : 2*K*(448*K) ≤ ε*stretch c n i := by
    rw [mul_comm ε,← div_le_iff₀ e,stretch,Real.le_log_iff_exp_le
      (div_pos (norm_pos_iff.mpr (regular_point g.regular l.le)) u),le_div_iff₀ u]
    exact weaker d (le_max_right _ _) i l
  rw [rate_eq g]
  exact q c₀ (Nat.zero_lt_of_lt l) g t (weaker d (le_max_left _ _))
    ((mul_le_mul_of_nonneg_right (le_max_right 1 C) (Weight.nonnegative _ _)).trans w) y h

public theorem earlier (k : 1 ≤ K) (e : 0 < ε) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
    ∀ {c : ℂ} {n i : ℕ}, ‖c‖ ≤ 2 → Scale c n ‖critical n c‖ K → i < n →
      Contacts.Deep c n L → C * Weight.energy c n ≤ 1 →
      ‖rate c i‖ ≤ ε*stretch c n i*‖rate c n‖ := by
  obtain ⟨R,L,C,j,p,y,q⟩ := control k e
  refine ⟨L,C,by linarith only [k,j,p],y,?_⟩
  intro c n i c₀ t l d w
  obtain ⟨b,g⟩ := chain t
  obtain ⟨b',s⟩ := construct (regular_deriv g.regular (Nat.succ_le_succ l.le))
  rw [rate_eq s]
  apply q c₀ t l d w
  have v : Weight.energy c n ≤ 1 := (le_mul_of_one_le_left (Weight.nonnegative _ _) y).trans w
  exact partner g s l t j (weaker d p) v

end Prefix

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
