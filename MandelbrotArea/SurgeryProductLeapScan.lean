module

public import MandelbrotArea.SurgeryProductLeapStep
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Extracting an isolated record before the chosen cutoff
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ProductCopy

public theorem scan (p : 0 < δ) (t : 1 ≤ T) (b : 1 ≤ B) (q : ℕ) (u : 0 < q) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
      ∀ᶠ n in atTop, δ ≤ Contacts.gain c n → ∀ j ≤ n,
        ∃ r ≤ j, ‖critical r c‖ ≤ C*‖critical j c‖ ∧
          (2*q*(r+1) ≤ 2*(n+1) ∨
            (2*(n+1) < 2*q*(r+1) ∧ Sharp c n r (2*q) T B)) := by
  obtain ⟨K,f,h⟩ := ProductCopy.half p b (2*q) (by omega)
  have y := one_le_mul_of_one_le_of_one_le f t
  refine ⟨(K*T)^(2*q),one_le_pow₀ y,?_⟩
  intro c s z
  filter_upwards [h s z] with n V
  intro g
  have G (m : ℕ) : ∀ j ≤ n, 2*q*(j+1) ≤ m*(n+1) →
      ∃ r ≤ j, ‖critical r c‖ ≤ (K*T)^m*‖critical j c‖ ∧
        (2*q*(r+1) ≤ 2*(n+1) ∨
          (2*(n+1) < 2*q*(r+1) ∧ Sharp c n r (2*q) T B)) := by
    induction m with
    | zero =>
      intro j _ l
      have a : 0 < 2*q*(j+1) := by positivity
      omega
    | succ m ih =>
      intro j l w
      obtain ⟨r,a,o⟩ := (Finset.range (j+1)).exists_min_image
        (fun k ↦ ‖critical k c‖) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero j))
      have i := Finset.mem_range.mp a
      have d := o j (Finset.mem_range.mpr (by omega))
      have D := d.trans (le_mul_of_one_le_left (norm_nonneg _)
        (one_le_pow₀ (n:=m+1) y))
      by_cases S : 2*q*(r+1) ≤ 2*(n+1)
      · exact ⟨r,by omega,D,Or.inl S⟩
      by_cases Y : Sharp c n r (2*q) T B
      · exact ⟨r,by omega,D,Or.inr ⟨not_le.mp S,Y⟩⟩
      obtain ⟨k,e,U⟩ := step f (V g) (not_le.mp S)
        (fun k b ↦ o k (Finset.mem_range.mpr (by omega))) Y
      have r' := Nat.le_of_mul_le_mul_left (show 2*q*(k+1) ≤ 2*q*(r+1) by omega)
        (show 0 < 2*q by omega)
      have R : 2*q*(r+1) ≤ 2*q*(j+1) := Nat.mul_le_mul_left (2*q) i
      rw [Nat.succ_mul m] at w
      obtain ⟨z',b',w',v'⟩ := ih k (by omega) (by omega)
      refine ⟨z',by omega,?_,v'⟩
      rw [pow_succ,mul_assoc]
      exact w'.trans (mul_le_mul_of_nonneg_left (U.trans
        (mul_le_mul_of_nonneg_left d (zero_le_one.trans y))) (pow_nonneg (zero_le_one.trans y) _))
  intro j l
  exact G _ j l (Nat.mul_le_mul_left _ (Nat.succ_le_succ l))

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
