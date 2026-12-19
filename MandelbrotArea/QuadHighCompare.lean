module

public import MandelbrotArea.QuadHighVelocity
public import MandelbrotArea.QuadProbeComparison
public import MandelbrotArea.QuadTaylorExclude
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
# Comparison under a small moment of arbitrary order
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
public theorem compare (N : ℕ) (k : 1 ≤ K) (p : 0 ≤ X) :
    ∃ R C : ℝ, K ≤ R ∧ 0 < C ∧
    ∀ {c x M : ℂ} {n i : ℕ} {b : ℕ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (6000*R) → C * energy c n (N+1) ≤ 1 →
      Probe c n i N M R K → 2*K*‖x‖*(448*K) ≤ 1 →
      ‖x‖*(rateCap N*stretch c n i) ≤ X → mass b n ≠ x*M := by
  have v := one_pos.trans_le k
  have nn : 0 ≤ Cutoff.allowance K + X := by unfold Cutoff.allowance; positivity
  obtain ⟨R,j,d⟩ := exclude k nn N
  have i₀ := k.trans j
  have l : 0 < R := v.trans_le j
  have b₀ : 0 < cost K N := by unfold cost; positivity
  refine ⟨R,3*cost K N*R,j,by positivity,?_⟩
  intro c x M n i b c₀ n₀ g s f u r e z m
  obtain ⟨G,H,a,t,w,q,a₀,t₀,h₀,h₁⟩ := r
  have o := regular_point g.regular le_rfl
  obtain ⟨B,V⟩ := tube g s j f
  have η := Test.view g V (weaker f (by linarith only [i₀]))
  have y := ((Test.budget g V s).subtract w x).increase (add_le_add le_rfl z)
  have a₁ := base g (weaker f (by linarith only [i₀]))
  have h₂ := s.lower.trans (mul_le_mul_of_nonneg_left a₁.1 v.le)
  have h₃ := a₁.2.trans (mul_le_mul_of_nonneg_left s.upper (by norm_num))
  have z₀ := (perturb k h₂ h₃ e a₀).1
  have z₁ := (perturb k h₂ h₃ e t₀).1
  obtain ⟨_,z₂,_⟩ := perturb k h₂ h₃ e h₀
  have x₀ : corrected (critical n c) (mass b n) (germ c n b) -
      x*corrected (critical n c) M H = germ c n b 0 - x*H 0 := by
    unfold corrected
    rw [m]
    ring
  rw [x₀] at z₂
  have a₂ : ‖1-x*a‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [z₀])
  have a₄ : ‖1-x*t‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [z₁])
  have r := η.subtract q x
  have v₁ := sub_eq_zero.mpr m
  rw [v₁] at r y
  apply d c₀ n₀ s (weaker f (by linarith only [i₀])) y r a₂ a₄ z₂
  obtain ⟨r₁,t₁⟩ := chart o (K:=1) le_rfl (weaker f (by linarith only [i₀]))
  rw [one_mul] at t₁
  have e₁ : Fits (germ c n b) N R (cost K N*energy c n (N+1)) :=
    prefix_fit g t₁ s g le_rfl (weaker f (by linarith only [i₀])) N
  apply (e₁.pair h₁ x).mono le_rfl
  have r₂ : ‖x‖ ≤ 1 := by
    have z := one_le_mul_of_one_le_of_one_le (show 1 ≤ 2*K by linarith only [k])
      (show 1 ≤ 448*K by linarith only [k])
    linarith only [e,mul_le_mul_of_nonneg_right z (norm_nonneg x)]
  rw [le_div_iff₀ l]
  linarith only [u,mul_le_mul_of_nonneg_right r₂ (show 0 ≤ cost K N*energy c n (N+1)*R from
    mul_nonneg (mul_nonneg b₀.le (positive _ _ _)) l.le)]

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
