module

public import MandelbrotArea.QuadProbeSignal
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
# Uniform bounds on the coordinate change of a paired test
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
public lemma scales (k : 1 ≤ K) (u : 1 ≤ 2*K*‖y‖) (l : ‖y‖ ≤ 4*K)
    (v₀ : ‖1-v‖ ≤ 1/2) :
    y ≠ 0 ∧ ∃ w : ℂ, v*w = y ∧ 1 ≤ 4*K*‖w‖ ∧ ‖w‖ ≤ 8*K ∧ ‖w^2/y‖ ≤ 16*K := by
  have p := one_pos.trans_le k
  have y₀ : 0 < ‖y‖ := pos_of_mul_pos_right (one_pos.trans_le u) (by positivity)
  have b := norm_sub_norm_le 1 v
  have c := norm_sub_norm_le v 1
  rw [norm_one] at b c
  rw [norm_sub_rev] at c
  have d : 1/2 ≤ ‖v‖ := by linarith only [b,v₀]
  have t : ‖v‖ ≤ 2 := by linarith only [c,v₀]
  have e : 0 < ‖v‖ := by linarith
  have f := norm_pos_iff.mp e
  have z := norm_pos_iff.mp y₀
  refine ⟨z,y/v,mul_div_cancel₀ _ f,?_,?_,?_⟩
  · rw [norm_div,← mul_div_assoc,le_div_iff₀ e]
    linarith only [t,u]
  · rw [norm_div,div_le_iff₀ e]
    linarith only [l,mul_le_mul_of_nonneg_left d p.le]
  · rw [show (y/v)^2/y = y/v^2 by field_simp,norm_div,norm_pow,
      div_le_iff₀ (by positivity)]
    linarith only [l,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) d 2) p.le]

@[expose] public def annulusRange (K : ℝ) (m : ℕ) : ℝ := K+4*K*(8^m*(131072*K))
@[expose] public def annulusCost (K : ℝ) (m : ℕ) : ℝ := 65536*(K*(8^m*(131072*K)))^3

public theorem detect_at (k : 1 ≤ K) (v₀ : 0 ≤ X)
    (f : 16*K*(2*X) < (m:ℝ)*(7*π/1024)) :
    ∃ R D : ℝ, K ≤ R ∧ 0 < D ∧ R = annulusRange K m ∧ D = annulusCost K m ∧
    ∀ {u c J a v : ℂ} {F H : ℂ → ℂ},
      ‖c‖ ≤ 2 → u ≠ 0 → R*‖u‖ ≤ 4 → View u J F H a v R → Budget c J F X → J = 0 →
      ‖a‖ ≤ 2 → ‖1-v‖ ≤ 1/2 → 1 ≤ 2*K*‖H 0‖ → ‖H 0‖ ≤ 4*K →
      ∃ z ∈ ball (0:ℂ) R, R^2 < D * ‖symmetric H z - H 0‖ := by
  have p := one_pos.trans_le k
  let t := 131072*K
  let T := 8^m*t
  let R := K+4*K*T
  have e : 1 ≤ t := by unfold t; linarith
  have b := one_pos.trans_le e
  have t₀ : 0 < T := by unfold T; positivity
  refine ⟨R,65536*(K*T)^3,by unfold R; exact le_add_of_nonneg_right (by positivity),by positivity,
    rfl,rfl,?_⟩
  intro u c J a v F H c₀ u₀ h q y l a₀ v₁ j z
  obtain ⟨o,w,g,i,r,d⟩ := scales k j z v₁
  have w₀ : 0 < ‖w‖ := pos_of_mul_pos_right (one_pos.trans_le i) (by positivity)
  have d₀ : ‖w‖ ≤ t := by unfold t; linarith only [r,p]
  have d₁ : T < ‖w‖*R := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right i t₀.le,mul_pos w₀ p]
  have d₂ : 4096*‖a*w^2/H 0‖ ≤ t := by
    rw [mul_div_assoc,norm_mul]
    unfold t
    linarith only [mul_le_mul a₀ d (norm_nonneg _) (by norm_num)]
  have d₃ := (mul_le_mul_of_nonneg_right d (show 0 ≤ 2*X by positivity)).trans_lt f
  obtain ⟨x,hx,vx⟩ := signal q y c₀ u₀ l rfl o (norm_pos_iff.mp w₀)
    g d₀ d₁ h e d₂ m (le_refl T) d₃
  refine ⟨x,hx,?_⟩
  have l₀ := one_le_mul_of_one_le_of_one_le j (one_le_pow₀ i (n:=2))
  calc
    _ ≤ (2*K*‖H 0‖)*(4*K*‖w‖)^2 * R^2 := le_mul_of_one_le_left (sq_nonneg _) l₀
    _ = (32*K^3) * (‖H 0‖*‖w‖^2 * R^2) := by ring
    _ < (32*K^3) * (2048*T^3*‖symmetric H x - H 0‖) :=
      mul_lt_mul_of_pos_left vx (by positivity)
    _ = _ := by ring

public theorem detect (k : 1 ≤ K) (v₀ : 0 ≤ X) :
    ∃ R D : ℝ, K ≤ R ∧ 0 < D ∧ ∀ {u c J a v : ℂ} {F H : ℂ → ℂ},
      ‖c‖ ≤ 2 → u ≠ 0 → R*‖u‖ ≤ 4 → View u J F H a v R → Budget c J F X → J = 0 →
      ‖a‖ ≤ 2 → ‖1-v‖ ≤ 1/2 → 1 ≤ 2*K*‖H 0‖ → ‖H 0‖ ≤ 4*K →
      ∃ z ∈ ball (0:ℂ) R, R^2 < D * ‖symmetric H z - H 0‖ := by
  obtain ⟨m,f⟩ := exists_nat_gt (16*K*(2*X) / (7*π/1024))
  rw [div_lt_iff₀ (by positivity)] at f
  obtain ⟨R,D,j,y,_,_,a⟩ := detect_at k v₀ f
  exact ⟨R,D,j,y,a⟩

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
