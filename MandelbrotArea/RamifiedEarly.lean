module

public import MandelbrotArea.RamifiedSamples
public import MandelbrotArea.CriticalJump
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Small return derivatives force many earlier slow returns close to the same point
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

@[expose] public def Nearby (c : ℂ) (n m : ℕ) (r : ℝ) :=
  ∃ J : Finset ℕ, J.card = m ∧ ∀ j ∈ J, j < n ∧
    ‖dyn c (j+1)‖ ≤ r ∧ dist (critical j c) (critical n c) ≤ r * ‖critical n c‖

public theorem earlier (s : InfiniteReturns c) (m n : ℕ) (v : r ≤ 1)
    (l : 64^m * ‖dyn c (n+1)‖ ≤ r) : Nearby c n m r := by
  induction m generalizing n r with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ m ih =>
    rw [pow_succ,mul_comm ((64:ℝ)^m), mul_assoc] at l
    have t := norm_nonneg (dyn c (n+1))
    have k : 64*‖dyn c (n+1)‖ ≤ r :=
      le_trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left t (one_le_pow₀ (by norm_num))) (by norm_num)) l
    have p : 0 ≤ r := by linarith only [k,t]
    obtain ⟨i,w,y,z⟩ := jump_bounds s (n := n) (by linarith only [v,k])
    have d : dist (critical i c) (critical n c) ≤ (r/8) * ‖critical n c‖ := by
      linarith only [z,mul_le_mul_of_nonneg_right k (norm_nonneg (critical n c))]
    have b : ‖critical i c‖ ≤ 2*‖critical n c‖ := by
      have h := norm_sub_norm_le (critical i c) (critical n c)
      rw [dist_eq_norm] at d
      linarith only [d,h,mul_le_mul_of_nonneg_right v (norm_nonneg (critical n c)),
        norm_nonneg (critical n c)]
    obtain ⟨I,u,e⟩ := ih i (r := r/4) (by linarith only [v])
      (by linarith only [l,mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ (64:ℝ)^m)])
    refine ⟨insert i I,?_,?_⟩
    · have h : i ∉ I := fun a ↦ lt_irrefl _ (e _ a).1
      rw [Finset.card_insert_of_notMem h,u]
    intro j a
    rcases Finset.mem_insert.mp a with rfl|g
    · exact ⟨w,by linarith only [y,k,t],d.trans
        (mul_le_mul_of_nonneg_right (by linarith only [p]) (norm_nonneg _))⟩
    obtain ⟨j',o,f⟩ := e j g
    refine ⟨j'.trans w,by linarith only [p,o],(dist_triangle _ (critical i c) _).trans ?_⟩
    linarith only [mul_le_mul_of_nonneg_left b p,f,d,mul_nonneg p (norm_nonneg (critical n c))]

end
end MandelbrotArea.Periods.Ramified
