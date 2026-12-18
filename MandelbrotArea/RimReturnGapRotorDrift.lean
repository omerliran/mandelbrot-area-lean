module

public import MandelbrotArea.RimReturnGapLocalCoverage
import Ray.Analytic.Log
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
# A descent preserving proximity and an almost unit derivative ratio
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
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

namespace Rotor
variable {θ ν μ : ℝ}

public lemma short_step (s : NoShort c n) (a : 16*‖dyn c n‖ ≤ 1) :
    ∃ m, 0 < m ∧ m < n ∧ ‖dyn c m‖ ≤ 8*‖dyn c n‖ ∧
      dist (critical m c) (critical n c) ≤ 8*‖dyn c n‖*dist (critical n c) c ∧
      (‖dyn c n‖ ≤ 2*‖dyn c m‖ → StableDrop c n m) := by
  have i : 0 < n := by
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k] at a
    norm_num [dyn,mulAt,orbit] at a
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,e,Y,z⟩ := obstruction s p₀ F
  have U := stop_distance Q q e
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,z⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  have J : 0 < m := by
    by_contra! k
    rw [Nat.eq_zero_of_le_zero k] at N
    have B : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]
    linarith only [a,N,B]
  refine ⟨m,J,l,N,?_,fun b ↦ ⟨J,l,b,N,D,f,g,v,Q,w,q,e,Y,z⟩⟩
  rw [U,← chart_size Y z]
  linarith only [mul_le_mul_of_nonneg_left (short_radius s a Y z) (norm_nonneg (dyn c n))]

public lemma drift (q : 0 ≤ B) (e : 0 < ε) (j : ε ≤ 1)
    (a : 16*A ≤ ε) (v : (1+ε)*B ≤ A) (k : dist x y ≤ 8*A*dist y c) :
    (1+(64/ε)*B)*dist x c ≤ (1+(64/ε)*A)*dist y c := by
  have U : dist x c ≤ (1+8*A)*dist y c := by
    linarith only [k,dist_triangle x y c]
  have H : ε*B ≤ A-B := by linarith only [v]
  have Z : ε*A ≤ 2*(A-B) := by
    linarith only [H,mul_le_mul_of_nonneg_left (show B ≤ A by
      linarith only [H,mul_nonneg e.le q]) (sub_nonneg.mpr j)]
  have V : (1+(64/ε)*B)*(1+8*A) ≤ 1+(64/ε)*A := by
    field_simp
    linarith only [H,Z,mul_le_mul_of_nonneg_right a q,sub_nonneg.mp
      ((mul_nonneg e.le q).trans H)]
  exact (mul_le_mul_of_nonneg_left U (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right V dist_nonneg)

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
