module

public import MandelbrotArea.QuadBandEnergy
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
# A weighted test for critical points of the rescaled parameter
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Weight
open Punctures

public theorem bounded (p : 1 ≤ K) (t : 0 ≤ X) :
    ∃ L C : ℝ, 1000 ≤ L ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ},
      ‖c‖ ≤ 2 → 0 < n → Contacts.Deep c n L →
      ‖model n c‖ ≤ K → 1 ≤ K*‖model n c‖ →
      ‖deriv (model n) c‖ ≤ X → 1 < C * energy c n := by
  obtain ⟨D,d,h⟩ := bounded_growth p (mul_nonneg (one_pos.trans_le p).le t)
  let R := D+1
  have e := p.trans d
  have k := one_pos.trans_le p
  have v := one_pos.trans_le e
  have u : 1 ≤ R := by unfold R; linarith
  refine ⟨6000*R,D*352*K,by linarith,by positivity,?_⟩
  intro c n b j a w q l
  have o : model n c ≠ 0 := by
    rintro z
    rw [z,norm_zero,mul_zero] at q
    norm_num at q
  have g : dyn c (n+1) ≠ 0 := by
    rw [dyn_succ,show 2 * critical n c * dyn c n = 2*model n c by rw [model]; ring]
    exact mul_ne_zero two_ne_zero o
  obtain ⟨y,z⟩ := construct g
  have m₀ : ‖mass y n‖ ≤ K*X := by
    rw [z.variation.deriv,norm_mul] at l
    linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg (mass y n)),
      mul_le_mul_of_nonneg_left l k.le]
  obtain ⟨x,m,t₀⟩ := h b j z (show D < R by unfold R; linarith) a w q m₀
  have s := even z u a m
  have f : 352*‖model n c‖*‖x‖^2 * energy c n ≤ 352*K*R^2*energy c n := by
    have y := nonnegative c n
    have h₀ := (mem_ball_zero_iff.mp m).le
    gcongr
  have r := t₀.trans_le (mul_le_mul_of_nonneg_left (s.trans f) v.le)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg R)
  linarith only [r]

public theorem criterion (p : 1 ≤ K) :
    ∃ L C : ℝ, 1000 ≤ L ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ},
      ‖c‖ ≤ 2 → 0 < n → Contacts.Deep c n L →
      ‖model n c‖ ≤ K → 1 ≤ K*‖model n c‖ →
      deriv (model n) c = 0 → 1 < C * energy c n := by
  obtain ⟨L,C,l,t,h⟩ := bounded p (le_refl 0)
  refine ⟨L,C,l,t,?_⟩
  intro c n b j d x y u
  exact h b j d x y (by rw [u,norm_zero])

public theorem nonattracting (p : 1024 ≤ K) :
    ∃ L C : ℝ, 1000 ≤ L ∧ 0 < C ∧ ∀ {c : ℂ} {n : ℕ},
      c ∉ attracting → ‖c‖ ≤ 2 → 0 < n → Contacts.Deep c n L →
      ‖model n c‖ ≤ K → C*energy c n ≤ 1 → deriv (model n) c ≠ 0 := by
  obtain ⟨L,C,u,v,w⟩ := criterion (show 1 ≤ K by linarith)
  refine ⟨L,C,u,v,?_⟩
  intro c n h j a d e l b
  have q := Rescaling.Span.Motion.floor h (weaker d u)
  have r : 1 ≤ K * ‖model n c‖ := by
    linarith only [q,mul_le_mul_of_nonneg_right p (norm_nonneg (model n c))]
  exact l.not_gt (w j a d e r b)

end Weight

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
