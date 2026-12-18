module

public import MandelbrotArea.LandingFast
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
# Small derivatives on the way from a fixed annulus to a deep return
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


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}

public lemma Fast.product (d : Fast c r A) (s : InfiniteReturns c)
    (h : Previous c k q (2*size c q)) (u : size c q < r)
    (a : (2*10^60)^p ≤ A) :
    (size c k)^p * ‖dyn c k‖ < (size c q)^p * ‖dyn c q‖ := by
  have g : 0 < size c q := size_pos s ((Nat.zero_le _).trans_lt h.lt)
  have x : 0 ≤ size c k := norm_nonneg _
  calc
    (size c k)^p * ‖dyn c k‖ ≤ (2*10^60*size c q)^p * ‖dyn c k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x (by linarith only [h.start]) p) (norm_nonneg _)
    _ = (size c q)^p * ((2*10^60)^p*‖dyn c k‖) := by rw [mul_pow];ring
    _ < _ := mul_lt_mul_of_pos_left
      ((mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans_lt (d.jump s h u)) (by positivity)

public theorem Fast.descend {q : ℕ} (d : Fast c r A) (s : InfiniteReturns c)
    (a : (2*10^60)^p ≤ A) (b : ‖dyn c q‖ ≤ A)
    (l : 0 < q) (u : size c q < r) :
    ∃ j, 0 < j ∧ j < q ∧ r ≤ size c j ∧ size c j < 2*10^60*r ∧
      (size c j)^p * ‖dyn c j‖ < (size c q)^p * ‖dyn c q‖ := by
  have g : 0 < size c q := size_pos s l
  obtain ⟨k,h⟩ := previous l (by linarith : size c q < 2*size c q)
  have v : 1 ≤ A := le_trans (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2*10^60)) a
  obtain ⟨m,e⟩ := d.predecessor s h u v b
  have t := d.product s h u a
  have y := h.lt
  rcases le_or_gt r (size c k) with w|w
  · exact ⟨k,m,y,w,by linarith only [u,h.start],t⟩
  obtain ⟨j,jp,jk,p,q,z⟩ := Fast.descend d s a (e.le.trans b) m w
  exact ⟨j,jp,jk.trans y,p,q,z.trans t⟩
termination_by q
decreasing_by omega

end Landing

end
end MandelbrotArea.Periods.Ramified
