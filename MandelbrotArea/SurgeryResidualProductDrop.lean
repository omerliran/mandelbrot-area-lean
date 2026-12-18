module

public import MandelbrotArea.SurgeryResidualProductDescent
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
# Decreasing a localized obstruction to its earliest record
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ResidualProduct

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

public lemma drop (s : c ∉ attracting) (k : 1 ≤ K) (p : 0 < d)
    (b : Budget c n K d) (a : Span.scaleCost ≤ A) (u : 0 < T) (w : 2 ≤ H)
    (l : m ≤ n)
    (h : ¬ Allowed c (critical n c) (n-m) (1/(A*K)*d*‖dyn c n‖) (C*(d*‖dyn c n‖))) :
    ∃ i j, i+j+m < n ∧ Record c i d H T ∧
      dist (critical i c) (critical n c) ≤ (C+2*T)*(d*‖dyn c n‖) ∧
      A*K*(‖critical j c‖^2*‖dyn c i‖) < d*‖dyn c n‖ := by
  have o := one_pos.trans_le (Span.scale_one.trans a)
  have q := one_pos.trans_le k
  unfold Allowed at h
  push Not at h
  obtain ⟨y,j,t,z,V⟩ := h
  rw [mul_assoc (1/(A*K)),one_div,lt_inv_mul_iff₀ (by positivity)] at V
  obtain ⟨i,r,Y,X,W⟩ := descend p u w c y
  have L : d ≤ A*K*‖critical j c‖^2 := by
    rw [mul_comm A K]
    exact (b.early s k (by omega : j ≤ n)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left a q.le) (sq_nonneg _))
  have B : ‖dyn c y‖ < ‖dyn c n‖ := by
    apply lt_of_mul_lt_mul_left _ p.le
    rw [← mul_assoc] at V
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right L (norm_nonneg _)) V
  refine ⟨i,j,by omega,Y,?_,?_⟩
  · linarith only [dist_triangle (critical i c) (critical y c) (critical n c),z,W,
      mul_lt_mul_of_pos_left B (mul_pos u p)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left X (sq_nonneg _)) (by positivity)) V

end ResidualProduct

end
end MandelbrotArea.Periods.Surgery
