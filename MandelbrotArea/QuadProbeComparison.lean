module

public import MandelbrotArea.QuadProbePartner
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
# No bounded-cost cancellation by a small coefficient at a deep return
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
open Punctures

public lemma tube (g : Chain c n b) (s : Scale c n r K) (v : K ≤ R)
    (d : Contacts.Deep c n (6000*R)) :
    ∃ D : ℝ, Tube c n r D (6*R*r) := by
  have j : 1 ≤ 6*R := by linarith only [s.one,v]
  obtain ⟨D,a⟩ := chart s.nz j (by convert d using 1; ring)
  rw [s.radius] at a
  have p : 0 < r := s.radius ▸ norm_pos_iff.mpr s.nz
  refine ⟨D,a,p,?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (regular_deriv g.regular (Nat.le_succ n)))
  rw [a.size]
  have t := s.upper.trans v
  rw [← s.dyn] at t
  linarith only [mul_le_mul_of_nonneg_right t p.le]

public theorem compare_at (k : 1 ≤ K) (p : 0 ≤ X)
    (f₀ : 16*K*(2*(Cutoff.allowance K + X)) < (m:ℝ)*(7*π/1024)) :
    ∃ R C : ℝ, K ≤ R ∧ 0 < C ∧ R = annulusRange K m ∧ C = annulusCost K m*353*K ∧
    ∀ {c x M : ℂ} {n : ℕ} {A D : ℝ} {b : ℕ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (6000*R) → C * Weight.energy c n ≤ 1 →
      Partner c n M R A D → 2*K*‖x‖*A ≤ 1 → ‖x‖*D ≤ X → mass b n ≠ x*M := by
  have v := one_pos.trans_le k
  have nn : 0 ≤ Cutoff.allowance K + X := by unfold Cutoff.allowance; positivity
  obtain ⟨R,Y,j,l,i₀,i₁,d⟩ := detect_at k nn f₀
  have i := k.trans j
  refine ⟨R,Y*353*K,j,by positivity,i₀,by rw [i₁],?_⟩
  intro c x M n A D b c₀ n₀ g s f u r e z m
  obtain ⟨G,H,a,t,w,q,a₀,t₀,h₀,h₁⟩ := r
  have o := regular_point g.regular le_rfl
  obtain ⟨B,V⟩ := tube g s j f
  have r₀ : R*‖critical n c‖ ≤ 4 := by
    have b₀ := f 0 n₀
    rw [show critical 0 c = c by rfl] at b₀
    linarith only [b₀,c₀]
  have η := view g V (weaker f (by linarith only [i]))
  have y := ((budget g V s).subtract w x).increase (add_le_add le_rfl z)
  have a₁ := base g (weaker f (by linarith only [i]))
  have h₂ := s.lower.trans (mul_le_mul_of_nonneg_left a₁.1 v.le)
  have h₃ := a₁.2.trans (mul_le_mul_of_nonneg_left s.upper (by norm_num))
  have z₀ := (perturb k h₂ h₃ e a₀).1
  have z₁ := (perturb k h₂ h₃ e t₀).1
  obtain ⟨_,z₂,z₃⟩ := perturb k h₂ h₃ e h₀
  have x₀ : corrected (critical n c) (mass b n) (germ c n b) -
      x*corrected (critical n c) M H = germ c n b 0 - x*H 0 := by
    unfold corrected
    rw [m]
    ring
  rw [x₀] at z₂ z₃
  have a₂ : ‖1-x*a‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [z₀])
  have a₃ : ‖1-(1-x*t)‖ ≤ 1/2 := by rwa [sub_sub_cancel]
  obtain ⟨w,t₁,r₁⟩ := d c₀ o r₀ (η.subtract q x) y (sub_eq_zero.mpr m) a₂ a₃ z₂ z₃
  have b₁ := combination k ((norm_nonneg _).trans a₀) i g f s.upper h₁ e t₁
  linarith only [r₁,mul_le_mul_of_nonneg_left b₁ l.le,
    mul_le_mul_of_nonneg_right u (sq_nonneg R)]

public theorem compare (k : 1 ≤ K) (p : 0 ≤ X) :
    ∃ R C : ℝ, K ≤ R ∧ 0 < C ∧
    ∀ {c x M : ℂ} {n : ℕ} {A D : ℝ} {b : ℕ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Chain c n b → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (6000*R) → C * Weight.energy c n ≤ 1 →
      Partner c n M R A D → 2*K*‖x‖*A ≤ 1 → ‖x‖*D ≤ X → mass b n ≠ x*M := by
  obtain ⟨m,f⟩ := exists_nat_gt (16*K*(2*(Cutoff.allowance K + X)) / (7*π/1024))
  rw [div_lt_iff₀ (by positivity)] at f
  obtain ⟨R,D,j,y,_,_,a⟩ := compare_at k p f
  exact ⟨R,D,j,y,a⟩

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
