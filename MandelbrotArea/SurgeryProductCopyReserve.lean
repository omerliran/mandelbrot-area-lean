module

public import MandelbrotArea.SurgeryProductCopySmall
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
# A return smaller than the entire prefix yields a large univalence disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductCopy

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

public theorem reserve (s : c ∉ attracting) (t : 1 ≤ T) (b : 1 ≤ B)
    (g : max T (12800000*B) ≤ H) (a : ‖critical m c‖ ≤ K*‖critical j c‖)
    (y : Best c n i j L) (o : 1 ≤ L) (v : 100000*(128*B)*K^2 ≤ L)
    (h : ∀ k ≤ i, H*K*‖critical j c‖ < ‖critical k c‖)
    (z : B < ‖dyn c (m+1)‖) :
    i < m ∧ (∀ k ≤ i, T*‖critical m c‖ < ‖critical k c‖) ∧ Replica c i m B := by
  have l := (le_max_left _ _).trans g
  have w := (le_max_right _ _).trans g
  have r := t.trans l
  have Y (k) (u : k ≤ i) : H*‖critical m c‖ < ‖critical k c‖ := by
    rw [mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left a (zero_le_one.trans r)).trans_lt (h k u)
  have o' := one_pos.trans_le b
  have d (k) (u : k ≤ i) : 100000*(128*B)*‖critical m c‖^2 ≤ ‖critical k c‖^2 := by
    have e := pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans r) (norm_nonneg _)) (Y k u).le 2
    rw [mul_pow] at e
    apply le_trans _ e
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : H ≤ H^2 := by nlinarith only [r]
    linarith only [this,w]
  refine ⟨lt_of_not_ge (fun e ↦ (Y m e).not_ge
    (le_mul_of_one_le_left (norm_nonneg _) r)),?_,?_⟩
  · intro k u
    exact (mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans_lt (Y k u)
  exact replica s b z (window s y (one_pos.trans_le o) (by positivity) v a d)

end ProductCopy

end
end MandelbrotArea.Periods.Surgery
