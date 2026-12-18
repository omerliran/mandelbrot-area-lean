module

public import MandelbrotArea.QuadBandEffective
public import MandelbrotArea.RescaleMotionFloor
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
# An unconditional obstruction at stationary deep returns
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

open Punctures

public theorem bounded_growth (p : 1 ≤ K) (m₀ : 0 ≤ X) :
    ∃ C : ℝ, K ≤ C ∧ ∀ {c : ℂ} {n : ℕ} {b : ℕ → ℂ} {R : ℝ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → C < R → Contacts.Deep c n (6000*R) →
      ‖model n c‖ ≤ K → 1 ≤ K*‖model n c‖ → ‖mass b n‖ ≤ X →
      ∃ z ∈ ball (0:ℂ) R,
        R^2 < C * ‖symmetric (germ c n b) z - germ c n b 0‖ := by
  have v := one_pos.trans_le p
  let D := Cutoff.allowance K + 16*π*X
  have dn : 0 ≤ D := by unfold D Cutoff.allowance; positivity
  obtain ⟨m,f⟩ := exists_nat_gt (24*K*D / (7*π/1024))
  rw [div_lt_iff₀ (by positivity)] at f
  let t := 49152*K
  let T := 8^m*t
  have pt : 1 ≤ t := by unfold t; linarith
  have e := one_pos.trans_le pt
  have y : 0 < T := by unfold T; positivity
  let C := max (max K X) (max (2*K*T) (8192*(K*T)^3))
  have c₁ : K ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have c₂ : 2*K*T ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have c₄ : X ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have c₃ : 8192*(K*T)^3 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,c₁,?_⟩
  intro c n b R u l g d h q w j
  let a := germ c n b 0
  have k := c₁.trans d.le
  have a₀ := (p.trans c₁).trans d.le
  obtain ⟨i,v₀,x,b₁,b₂,b₃,b₄⟩ := Effective.factors g u l p q w k
    (j.trans (c₄.trans d.le)) h
  have o : 0 < ‖a‖ := pos_of_mul_pos_right (one_pos.trans_le i) v.le
  have ox : 0 < ‖x‖ := pos_of_mul_pos_right (one_pos.trans_le b₂) (by positivity)
  have g₁ : T < ‖x‖*R := by
    linarith only [mul_lt_mul_of_pos_left (c₂.trans_lt d) ox,mul_le_mul_of_nonneg_right b₂ y.le]
  have r := norm_pos_iff.mpr (regular_point g.regular le_rfl)
  have k₁ : 4096*‖x^2/a‖ ≤ t := by unfold t a; linarith only [b₄]
  have k₂ : ‖x‖ ≤ t := by unfold t; linarith only [b₃,p]
  have z := (comparison u g (show Scale c n ‖critical n c‖ K from ⟨p,rfl,q,w⟩)
    k h (zone_measurable _ _) (fun _ z ↦ inclusion r ox k₂ g₁ v₀ z)).2
  have b₀ := (mul_le_mul_of_nonneg_left z (norm_nonneg (x^2/a))).trans_lt (show
      ‖x^2/a‖ * (2*(Cutoff.allowance K + 16*π*‖mass b n‖)) < m*(7*π/1024) by
    apply lt_of_le_of_lt _ f
    have t₀ : Cutoff.allowance K + 16*π*‖mass b n‖ ≤ D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left j (by positivity))
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t₀ (by norm_num : (0:ℝ) ≤ 2))
      (norm_nonneg _)).trans (by unfold a; linarith only [mul_le_mul_of_nonneg_right b₄ dn]))
  obtain ⟨z,mz,s⟩ := Effective.coordinate g (a:=a) rfl (norm_pos_iff.mp o)
    (norm_pos_iff.mp ox) b₁ k₁ pt (weaker h (by linarith only [a₀])) m (le_refl T) g₁ b₀
  refine ⟨z,mz,?_⟩
  have w₀ := one_le_mul_of_one_le_of_one_le i (one_le_pow₀ b₂ (n:=2))
  calc
    _ ≤ (K*‖a‖)*(2*K*‖x‖)^2 * R^2 := le_mul_of_one_le_left (sq_nonneg _) w₀
    _ = (4*K^3) * (‖a‖*‖x‖^2 * R^2) := by ring
    _ < (4*K^3) * (2048*T^3*‖symmetric (germ c n b) z - a‖) :=
      mul_lt_mul_of_pos_left s (by positivity)
    _ = 8192*(K*T)^3*‖symmetric (germ c n b) z - a‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right c₃ (norm_nonneg _)

public theorem stationary_growth (p : 1 ≤ K) :
    ∃ C : ℝ, K ≤ C ∧ ∀ {c : ℂ} {n : ℕ} {b : ℕ → ℂ} {R : ℝ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → C < R → Contacts.Deep c n (6000*R) →
      ‖model n c‖ ≤ K → 1 ≤ K*‖model n c‖ → deriv (model n) c = 0 →
      ∃ z ∈ ball (0:ℂ) R,
        R^2 < C * ‖symmetric (germ c n b) z - germ c n b 0‖ := by
  obtain ⟨C,k,h⟩ := bounded_growth p (le_refl 0)
  refine ⟨C,k,?_⟩
  intro c n b R j l g d a w v e
  exact h j l g d a w v (by rw [g.stationary.mp e,norm_zero])

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
