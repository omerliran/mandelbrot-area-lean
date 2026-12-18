module

public import MandelbrotArea.ReturnAlongLeg
public import MandelbrotArea.FiniteScale
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A uniform bound on the interval to the first center

Every point except the center has a finite track. The normalized return
is bounded on the closed interval and vanishes at the center. Its endpoint
derivative is precisely half the derivative of the multiplier there.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c t : ℝ} {q : ℕ}

@[expose] public def height (q : ℕ) (c : ℝ) : ℝ := Q c q*d c q

public lemma differentiable_d (c : ℝ) (i : ℕ) : DifferentiableAt ℝ (fun t ↦ d t i) c := by
  induction i with
  | zero => simp [d,dyn,orbit]
  | succ i ih =>
    rcases eq_or_ne i 0 with e|e
    · simp [e,d_one]
    · simp only [d_next _ (Nat.pos_of_ne_zero e)]
      exact (differentiableAt_const _ |>.mul (diff c i).differentiableAt).mul ih

public lemma Hit.height_zero (h : Hit c q) : height q c = 0 := by
  rw [height,h.vanishes,zero_mul]

public lemma Hit.slope (h : Hit c q) : HasDerivAt (height q) (u c q*d c q) c := by
  have a := (diff c q).mul (differentiable_d c q).hasDerivAt
  rw [h.vanishes,zero_mul,add_zero] at a
  exact a

public lemma norm_d (c : ℝ) (q : ℕ) : |d c q| = ‖dyn (c:ℂ) (q-1)‖ := by
  rw [← coe_d,Complex.norm_real,Real.norm_eq_abs]

namespace Row
variable (r : Row c q)
include r

public theorem along (v : t ∈ Ico c r.record.root) : Track t q := by
  refine ⟨r.pos,r.second_closer v,fun {i} p l ↦ ?_⟩
  have k : t ∈ Icc c r.record.root := ⟨v.1,v.2.le⟩
  have a := r.persists k p (by omega) l.ne
  have b := r.persists k (by omega : 0 < i+q) (by omega) (by omega)
  rcases mul_pos_iff.mp (r.persists_shift v p l) with h|h
  · rw [abs_of_pos h.2] at a
    rw [abs_of_pos h.1] at b
    exact Or.inl (lt_min a b)
  · rw [abs_of_neg h.2] at a
    rw [abs_of_neg h.1] at b
    exact Or.inr (max_lt (by linarith) (by linarith))

public theorem bound (v : t ∈ Icc c r.record.root) : -(86/3) < height q t ∧ height q t ≤ 0 := by
  rcases v.2.lt_or_eq with w|w
  · have h : t ∈ Ico c r.record.root := ⟨v.1,w⟩
    have m := (r.along h).upper
    rw [← norm_d,← abs_mul,abs_of_neg (r.orientation_along h)] at m
    exact ⟨by unfold height; linarith,(r.orientation_along h).le⟩
  · rw [w,r.record.hit.height_zero]
    norm_num

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
