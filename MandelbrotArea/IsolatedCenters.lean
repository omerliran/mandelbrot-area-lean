module

public import MandelbrotArea.PhaseCost
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
When the disk also excludes other centers of the same
period, the antipode of a moving preimage provides a reference
point at exactly the right scale. This removes the logarithm.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Schottky
noncomputable section

variable {a : ℂ} {r : ℝ} {n k m : ℕ} {g : ℂ → ℂ}

@[expose] public def isolated (a : ℂ) (r : ℝ) (n : ℕ) :=
  clear a r n ∧ ∀ t ∈ ball a r, critical n t = 0 → t = a

public lemma Pull.misses_neg (p : Pull a r m g) (b : g a = critical k a)
    (h : isolated a r (k+m)) (u : 0 < m) : ∀ t ∈ ball a r, critical k t ≠ -g t := by
  intro t ht e
  have w : critical (k+m) t = 0 := by
    rw [← critical_split,e]
    have s := p.ends t ht
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
    rwa [iterate_succ_apply,quad,neg_sq]
  obtain rfl := h.2 _ ht w
  rw [b] at e
  exact h.1 _ ht k (by omega)
    ((mul_eq_zero.mp (by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e :
      (2:ℂ)*critical k t = 0)).resolve_left two_ne_zero)

public lemma Pull.nonzero' (p : Pull a r m g) (h : clear a r (k+m)) (u : 0 < m) :
    ∀ t ∈ ball a r, g t ≠ 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  exact p.nonzero h (by omega)

public theorem antipode (h : isolated a r (k+m)) (y : 0 < r)
    (e : critical (k+m) a = 0) (u : 0 < m) :
    r*‖centerDerivative a (k+m)‖*‖dyn a k‖ ≤
      25344*‖dyn a (k+m)‖^2 * ‖critical k a‖ := by
  obtain ⟨g,w,b,l⟩ := Pull.exists_crossing h.1 y e
  have m0 := mem_ball_self (x := a) y
  have t := w.nonzero' h.1 u
  have p (z) (hz : z ∈ ball a r) := h.1 z hz k (by omega)
  have a1 : AnalyticOnNhd ℂ (critical k) (ball a r) :=
    fun z _ ↦ (critical_entire _).analyticAt z
  have q := schottky (a1.div w.ana.neg (fun z hz ↦ neg_ne_zero.mpr (t z hz))) y
    (fun z hz ↦ div_ne_zero (p z hz) (neg_ne_zero.mpr (t z hz)))
    (fun z hz v ↦ w.misses_neg b h u z hz
      ((div_eq_one_iff_eq (neg_ne_zero.mpr (t z hz))).mp v))
  have j := (((critical_entire k a).hasDerivAt).fun_div
    (w.ana a m0).differentiableAt.hasDerivAt.neg (neg_ne_zero.mpr (t a m0))).deriv
  have v := p a m0
  have j' : deriv (fun z ↦ critical k z / (-g) z) a =
      -(deriv (critical k) a - deriv g a)/critical k a := by
    rw [j,Pi.neg_apply,b]
    field_simp
    ring
  rw [j',Pi.neg_apply,b,div_neg,div_self v,norm_neg,norm_one,Real.log_one,abs_zero,
    norm_div,norm_neg,← mul_div_assoc,div_le_iff₀ (norm_pos_iff.mpr v)] at q
  have s := congrArg norm l
  simp only [norm_mul] at s
  rw [centerDerivative,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by simp]
  calc
    _ = 2*r*‖dyn a (k+m)‖*(‖dyn a k‖*‖deriv (critical (k+m)) a‖) := by ring
    _ = 2*‖dyn a (k+m)‖^2 * (r*‖deriv (critical k) a - deriv g a‖) := by rw [s]; ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left q (sq_nonneg ‖dyn a (k+m)‖)]

end
end MandelbrotArea.Schottky
