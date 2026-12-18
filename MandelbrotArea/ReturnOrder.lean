module

public import MandelbrotArea.RealSigns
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
# Order of the returns to a real restrictive interval

The order in each noncentral translate follows from its common sign.
It gives the order of the next return as a function of the absolute
value of the current one, up to reversal.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

@[expose] public def Q (c : ℝ) (i : ℕ) := ((quad (c:ℂ))^[i] 0).re

public lemma coe_Q (c : ℝ) (i : ℕ) : (Q c i:ℂ) = (quad (c:ℂ))^[i] 0 := by
  obtain ⟨x,h⟩ := Doubling.real_orbit c i
  simp [Q,h]

public lemma Q_zero (c : ℝ) : Q c 0 = 0 := by simp [Q]

public lemma Q_next (c : ℝ) (i : ℕ) : Q c (i+1) = Q c i^2+c := by
  have a := coe_Q c (i+1)
  rw [iterate_succ_apply',quad,← coe_Q] at a
  exact_mod_cast a

public lemma Q_norm (c : ℝ) (i : ℕ) : Doubling.distance (c:ℂ) i = |Q c i| := by
  rw [Doubling.distance,← coe_Q,Complex.norm_real,Real.norm_eq_abs]

/-- We allow period one as well as all true renormalization periods. -/
public structure Row (c : ℝ) (q : ℕ) : Prop where
  infinite : UnboundedLevels (c:ℂ)
  level : q = 1 ∨ HasLevel (c:ℂ) q

@[expose] public def Goes (x y : ℕ → ℝ) :=
  (∀ k l : ℕ, x k ≤ x l → y k ≤ y l) ∨ (∀ k l : ℕ, x k ≤ x l → y l ≤ y k)

public lemma Goes.trans {x y z : ℕ → ℝ} (a : Goes x y) (b : Goes y z) : Goes x z := by
  rcases a with a|a <;> rcases b with b|b
  · exact Or.inl fun k l h ↦ b _ _ (a k l h)
  · exact Or.inr fun k l h ↦ b _ _ (a k l h)
  · exact Or.inr fun k l h ↦ b _ _ (a k l h)
  · exact Or.inl fun k l h ↦ b _ _ (a k l h)

@[expose] public def X (c : ℝ) (q k : ℕ) := Q c (q*k)
@[expose] public def Y (c : ℝ) (q k : ℕ) := X c q k / Q c q

namespace Row

variable {c : ℝ} {q i : ℕ} (r : Row c q)
include r

public lemma pos : 0 < q := by
  rcases r.level with h|⟨_,_,d⟩
  · omega
  · exact d.pos

public lemma nonzero (i : ℕ) (p : 0 < i) : Q c i ≠ 0 := by
  intro e
  apply r.infinite.no_repeat 0 p
  rw [iterate_zero_apply,← coe_Q,e,Complex.ofReal_zero]

public lemma signs (p : 0 < i) (l : i < q) :
    (∀ k, 0 ≤ Q c (i+q*k)) ∨ (∀ k, Q c (i+q*k) ≤ 0) := by
  rcases r.level with h|⟨_,_,d⟩
  · omega
  have t (k : ℕ) := d.same_direction r.infinite p l k
  simp only [← coe_Q,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_add_eq_add_abs_iff] at t
  rcases (r.nonzero i p).lt_or_gt with n|n
  · exact Or.inr fun k ↦ ((t k).resolve_left (fun h ↦ n.not_ge h.1)).2
  · exact Or.inl fun k ↦ ((t k).resolve_right (fun h ↦ n.not_ge h.1)).2

public lemma phase (p : 0 < i) (l : i ≤ q) :
    Goes (fun k ↦ |X c q k|) (fun k ↦ Q c (i+q*k)) := by
  induction i,p using Nat.le_induction with
  | base =>
    left
    intro k j h
    simp only [Nat.add_comm 1,Q_next]
    exact add_le_add_left (sq_le_sq.mpr h) _
  | succ i p ih =>
    apply (ih (by omega)).trans
    simp only [Nat.succ_add,Q_next]
    rcases r.signs p l with h|h
    · left
      exact fun k j e ↦ add_le_add_left (pow_le_pow_left₀ (h k) e _) _
    · right
      intro k j e
      have a : |Q c (i+q*j)| ≤ |Q c (i+q*k)| := by
        rw [abs_of_nonpos (h j),abs_of_nonpos (h k)]
        exact neg_le_neg e
      exact add_le_add_left (sq_le_sq.mpr a) _

public lemma returns : Goes (fun k ↦ |Y c q k|) (fun k ↦ Y c q (k+1)) := by
  have a : Goes (fun k ↦ |Y c q k|) (fun k ↦ |X c q k|) := by
    left
    intro k j h
    simp only [Y,abs_div] at h
    exact (div_le_div_iff_of_pos_right (abs_pos.mpr (r.nonzero q r.pos))).mp h
  apply (a.trans (r.phase r.pos le_rfl)).trans
  simp only [Y,X,show ∀ k : ℕ, q*(k+1)=q+q*k from fun k ↦ by rw [Nat.mul_succ,add_comm],div_eq_mul_inv]
  rcases (r.nonzero q r.pos).lt_or_gt with n|n
  · exact Or.inr fun k j e ↦ mul_le_mul_of_nonpos_right e (inv_nonpos.mpr n.le)
  · exact Or.inl fun k j e ↦ mul_le_mul_of_nonneg_right e (inv_nonneg.mpr n.le)

public lemma deeper (N : ℕ) :
    ∃ k : ℕ, N < k ∧ ∀ i : ℕ, 0 < i → i ≤ N → |Y c q k| < |Y c q i| := by
  obtain ⟨w,h,d⟩ := frequently_atTop.mp r.infinite (q*N+q+1)
  have t : q ∣ w := by
    rcases r.level with e|e
    · rw [e]; exact one_dvd _
    · exact Doubling.periods_dvd r.infinite e d (by omega)
  obtain ⟨k,rfl⟩ := t
  refine ⟨k,by exact (Nat.mul_lt_mul_left r.pos).mp (by omega),fun i pi li ↦ ?_⟩
  simp only [Y,X,abs_div]
  apply (div_lt_div_iff_of_pos_right (abs_pos.mpr (r.nonzero q r.pos))).mpr
  rw [← Q_norm,← Q_norm]
  apply Doubling.strict_visits r.infinite d dvd_rfl
  intro u
  have v := Nat.le_of_dvd (Nat.mul_pos r.pos pi) u
  have := Nat.mul_le_mul_left q li
  omega

end Row

end RealBounds

end
end MandelbrotArea.Periods.Renorm
