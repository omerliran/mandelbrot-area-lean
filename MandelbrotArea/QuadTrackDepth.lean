module

public import MandelbrotArea.QuadTrackBox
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
# Maintaining depth on a compact set of parameters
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
public lemma stretch_ge (h : Contacts.Deep c n (Real.exp t))
    (p : Scale c n r K) (l : i < n) : t ≤ stretch c n i := by
  have v := norm_pos_iff.mpr p.nz
  have w := norm_pos_iff.mpr (state_regular p l.le)
  rw [stretch,Real.le_log_iff_exp_le (div_pos w v),le_div_iff₀ v]
  exact h _ l

public lemma deep_of_stretch (p : Scale a n r K)
    (d : ∀ i < n, t ≤ stretch a n i) : Contacts.Deep a n t := by
  intro i l
  have w := norm_pos_iff.mpr (state_regular p l.le)
  have v := norm_pos_iff.mpr p.nz
  rw [← le_div_iff₀ v]
  have e := d i l
  unfold stretch at e
  linarith only [Real.log_le_sub_one_of_pos (div_pos w v),e]

public lemma relative (d : 0 < stretch c n i) (w : η ≤ 1/2) (l : i < n)
    (h : a ∈ box c n η) :
    stretch c n i ≤ 2*stretch a n i ∧ stretch a n i ≤ 2*stretch c n i := by
  have v := abs_le.mp (max_le_iff.mp (h i l)).1
  have e := mul_le_mul_of_nonneg_right w d.le
  constructor <;> linarith only [d,e,v.1,v.2]

public lemma retain (d : ∀ i < n, 2*T ≤ stretch c n i) (u : 0 < T)
    (w : η ≤ 1/2) (h : a ∈ box c n η) (p : Scale a n r K) :
    Contacts.Deep a n T := by
  apply deep_of_stretch p
  intro i l
  have j := d i l
  linarith only [j,(relative (by linarith only [u,j]) w l h).1]

public lemma compact (l : 0 < n) (w : η ≤ 1/2)
    (q : ∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K)
    (d : ∀ i < n, 4 ≤ stretch c n i) : IsCompact (frame c n ρ η) := by
  rw [Metric.isCompact_iff_isClosed_bounded]
  refine ⟨closed q,(Metric.isBounded_iff_subset_closedBall (0:ℂ)).mpr ⟨2,?_⟩⟩
  rintro a ⟨p,b⟩
  exact mem_closedBall_zero_iff.mpr (param_bound l
    (retain (T:=2) (by norm_num; exact d) (by norm_num) w b (q a p)))

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
