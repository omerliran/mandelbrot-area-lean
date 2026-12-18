module

public import MandelbrotArea.SurgeryProductPathGains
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
# Returning to a record without losing the critical radius
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace HalfProduct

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

public lemma minimum_slope (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (b : ResidualProduct.Budget c n K d) (u : j ≤ n)
    (h : ∀ i ≤ j, ‖critical j c‖ ≤ ‖critical i c‖) :
    d*‖dyn c j‖ ≤ 128*K*‖critical j c‖ := by
  have o := one_pos.trans_le k
  have t := div_pos v o
  have e : ∀ z ∈ ball c (d/K), (quad c)^[j] z ≠ 0 := by
    intro z m g
    exact (mem_ball.mp m).not_ge ((div_le_iff₀' o).mpr (b z ⟨_,u,g⟩))
  have p := norm_pos_iff.mpr (LocalSize.no_zero s j)
  have q := Span.free_slope t one_pos e (fun i l ↦ by rw [one_mul]; exact h i l)
    (le_of_eq (div_mul_cancel₀ (‖critical j c‖^2) t.ne').symm)
  rw [critical_step,mul_one,← mul_div_assoc,div_div_eq_mul_div,le_div_iff₀ v] at q
  apply le_of_mul_le_mul_right _ p
  linarith only [q]

@[expose] public def cost (T K : ℝ) := 1+256*T*K

public theorem shrink (s : c ∉ attracting) (k : 1 ≤ K) (v : 0 < d)
    (b : ResidualProduct.Budget c n K d) (u : j ≤ n)
    (t : 1 ≤ T) (a : 2 ≤ H) :
    ∃ h ≤ j, Record c h d H T ∧ ‖critical h c‖ ≤ cost T K*‖critical j c‖ ∧
      d*‖dyn c h‖ ≤ 128*K*‖critical j c‖ := by
  obtain ⟨i,l,U⟩ := (Finset.range (j+1)).exists_min_image (fun i ↦ ‖critical i c‖)
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
  have m := Nat.le_of_lt_succ (Finset.mem_range.mp l)
  have p := one_pos.trans_le t
  have o := one_pos.trans_le k
  have J := U j (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have E := minimum_slope s k v b (m.trans u)
    (fun r y ↦ U _ (Finset.mem_range.mpr (by omega)))
  obtain ⟨h,y,Q,F,D⟩ := ResidualProduct.descend v p a c i
  have I := dist_triangle (critical h c) (critical i c) 0
  rw [dist_zero_right,dist_zero_right] at I
  refine ⟨h,y.trans m,Q,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left J (by unfold cost; positivity))
    unfold cost
    linarith only [D,I,mul_le_mul_of_nonneg_left E p.le]
  exact (mul_le_mul_of_nonneg_left F v.le).trans
    (E.trans (mul_le_mul_of_nonneg_left J (by positivity)))

end HalfProduct

end
end MandelbrotArea.Periods.Surgery
