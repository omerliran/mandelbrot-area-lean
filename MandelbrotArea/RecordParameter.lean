module

public import MandelbrotArea.RecordIsolated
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

/-!
# The real parameter range past period two
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

public lemma trap (h : -(5/4:ℝ) ≤ t) (v : t < -1) (b : 0 ≤ a) (k : a ≤ t^2+t) :
    0 < (a^2+t)^2+t ∧ (a^2+t)^2+t ≤ t^2+t ∧ a^2+t < 0 := by
  have d : t^2+t ≤ 5/16 := by nlinarith
  have e : a^2+t < 0 := by nlinarith
  have f : 0 < t^2+t := by nlinarith
  have g : a^2 ≤ 5/16*(t^2+t) := by nlinarith
  refine ⟨?_,?_,e⟩
  · nlinarith [sq_nonneg (a^2), mul_le_mul_of_nonneg_right h (sq_nonneg a)]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (show a^2+2*t ≤ 0 by linarith)]

public lemma no_small_hit (h : -(5/4:ℝ) ≤ t) (v : t < -1) :
    ∀ j, Q t (j+1) ≠ 0 := by
  have p (j : ℕ) : (0 < Q t (j+1) ∧ Q t (j+1) ≤ t^2+t) ∨
      (∃ x : ℝ, 0 ≤ x ∧ x ≤ t^2+t ∧ Q t (j+1) = x^2+t) := by
    induction j with
    | zero => exact .inr ⟨0,le_rfl,by nlinarith,by rw [Q_next,Q_zero]⟩
    | succ j ih =>
      rw [Q_next]
      rcases ih with b|⟨x,d,e,f⟩
      · exact .inr ⟨_,b.1.le,b.2,rfl⟩
      rw [f]
      have y := trap h v d e
      exact .inl ⟨y.1,y.2.1⟩
  intro j
  rcases p j with b|⟨x,d,e,f⟩
  · exact b.1.ne'
  exact f.trans_ne (trap h v d e).2.2.ne

public lemma center_parameter (d : Hit a q) (s : 2 < q) :
    a < -(5/4:ℝ) := by
  have w : a ≠ 0 := by simpa [Q_next,Q_zero] using d.first 1 (by omega) (by omega)
  have p : a < 0 := by
    have z := d.vanishes
    rw [← Nat.sub_add_cancel d.pos,Q_next] at z
    exact lt_of_le_of_ne (by nlinarith) w
  have l : a < -1 := by
    by_contra! k
    have m : a ≠ -1 := by
      rintro rfl
      exact d.first 2 (by omega) s (by norm_num [Q_next,Q_zero])
    have e (j : ℕ) : a ≤ Q a j ∧ Q a j ≤ 0 := by
      induction j with
      | zero => rw [Q_zero]; exact ⟨p.le,le_rfl⟩
      | succ j ih => rw [Q_next]; constructor <;> nlinarith [ih.1,ih.2]
    have z := d.vanishes
    rw [← Nat.sub_add_cancel d.pos,Q_next] at z
    obtain ⟨b,f⟩ := e (q-1)
    nlinarith [lt_of_le_of_ne k m.symm]
  by_contra! y
  have u := no_small_hit y l (q-1)
  rw [Nat.sub_add_cancel d.pos] at u
  exact u d.vanishes

end Records

end
end MandelbrotArea.Rigidity.Segment
