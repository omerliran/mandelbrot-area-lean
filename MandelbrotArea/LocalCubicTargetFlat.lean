module

public import MandelbrotArea.LocalCubicTargetDisk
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

/-!
# A close weak visit without an early approach forces an almost identity disk
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Target
variable {w : ℕ → ℝ}

public lemma Segment.flat (b : 1 ≤ B) (p : 0 < r) (a : 8*B*A ≤ r) (u : 0 < A)
    (v : 16384*B*r ≤ R) (e : 2*dist (critical n c) y ≤ r)
    (t : Start c y m R) (h : Segment c n m k j A (16*B) C) : Flat c y (j-k) r B := by
  have l := h.early
  have g := h.short
  have d : A ≤ r := by linarith only [a,u,mul_le_mul_of_nonneg_right b u.le]
  have o : 2*r ≤ R := by linarith only [v,p,mul_le_mul_of_nonneg_right b p.le]
  have W : Backward.Inverse c (critical j c) (critical k c) (j-k) (R/2) := by
    refine land (by linarith only [p,o]) ?_ ?_
    · rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel l.le,← critical_eq]
    intro x w
    linarith only [t x (by omega),dist_triangle (critical x c) (critical j c) y,
      dist_triangle (critical j c) (critical n c) y,h.right,e,d,o]
  apply Target.flat b p (Nat.sub_pos_of_lt l) (by linarith only [v]) W h.derivative.le
  · have j : dist (critical k c) (critical j c) ≤ A := by
      linarith only [h.left,h.right,dist_triangle_right (critical k c) (critical j c)
        (critical n c)]
    exact (mul_le_mul_of_nonneg_left j (by linarith only [b] : 0 ≤ 8*B)).trans a
  rw [dist_comm]
  linarith only [h.left,e,d,dist_triangle (critical k c) (critical n c) y]

public theorem weak_flat (q : ℕ) (b : 1 ≤ B) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c y : ℂ} {n m : ℕ} {R r : ℝ},
      NoShort c (n+1) → 0 < r → r ≤ ‖critical n c‖ → 16384*B*r ≤ R →
      2*dist (critical n c) y ≤ r → 0 < m → n+1 ≤ q*m → Start c y m R →
      K*‖critical n c‖*‖dyn c (n+1)‖ ≤ r →
      ∃ k < m, Flat c y k r B := by
  obtain ⟨C,a,H⟩ := period q (show 1 ≤ 16*B by linarith only [b])
  have j : 1 ≤ 8*B := by linarith only [b]
  refine ⟨8*B*C,one_le_mul_of_one_le_of_one_le j a,?_⟩
  intro c y n m R r s p v e l u z t h
  have g := one_pos.trans_le j
  let A := r/(8*B)
  have x : 0 < A := div_pos p g
  have d : A ≤ r := div_le_self p.le j
  have f : 8*B*A ≤ r := le_of_eq (mul_div_cancel₀ _ g.ne')
  have w : Start c (critical n c) m A := by
    intro i k
    linarith only [d,t i k,dist_triangle (critical i c) (critical n c) y,l,e,p,
      mul_le_mul_of_nonneg_right b p.le]
  have q' : C*‖critical n c‖*‖dyn c (n+1)‖ ≤ A := by
    apply (le_div_iff₀ g).mpr
    linarith only [h]
  obtain ⟨k,i,F⟩ := H s x (d.trans v) u z w q'
  exact ⟨i-k,F.short,F.flat b p f x e l t⟩

end Target

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
