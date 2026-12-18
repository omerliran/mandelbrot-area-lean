module

public import MandelbrotArea.FiniteCycles
public import MandelbrotArea.RealJets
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
# Derivatives at antipodal real visits

After two opposite values, subsequent visits coincide. The derivative
identities along the common tail express the repeated crossing in terms
of the first crossing and the cycle multiplier.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

public structure Opposite (c : ℝ) (i j : ℕ) : Prop where
  pos : 0 < i
  lt : i < j
  nonzero : ∀ k, 0 < k → k ≤ j → Q c k ≠ 0
  equal : Q c j = -Q c i

variable {c : ℝ} {i j k : ℕ}

public lemma advance (e : Q c j = Q c i) (k : ℕ) : Q c (j+k) = Q c (i+k) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [← Nat.add_assoc,← Nat.add_assoc,Q_next,Q_next,ih]

public lemma crit_d (c : ℝ) (p : 0 < j) : critical (j-1) (c:ℂ) = Q c j := by
  rw [crit_Q,Nat.sub_add_cancel p]

public lemma crit_u (c : ℝ) (p : 0 < j) : deriv (critical (j-1)) (c:ℂ) = u c j := by
  rw [← coe_u,Nat.sub_add_cancel p]

public lemma d_ne (p : 0 < j) (u : ∀ k, 0 < k → k < j → Q c k ≠ 0) : d c j ≠ 0 := by
  rw [← Complex.ofReal_ne_zero,coe_d]
  apply dyn_before_return
  intro k v
  rw [crit_Q,Complex.ofReal_ne_zero]
  exact u _ (by omega) (by omega)

namespace Opposite
variable (h : Opposite c i j)
include h

public lemma positive : 0 < j := h.pos.trans h.lt

public lemma dyn (r : 0 < k) (p : k ≤ j) : d c k ≠ 0 :=
  d_ne r (fun _ a b ↦ h.nonzero _ a (b.le.trans p))

public lemma extend (p : 0 < k) :
    Q c (j+k) = Q c (i+k) ∧
    d c (j+k)*d c i = -(d c j*d c (i+k)) ∧
    (u c (j+k)-u c (i+k))*d c j = (u c j+u c i)*d c (j+k) := by
  induction k,p using Nat.le_induction with
  | base =>
    rw [Q_next,Q_next,d_next _ h.positive,d_next _ h.pos,u_next,u_next,h.equal,neg_sq]
    exact ⟨rfl,by ring,by ring⟩
  | succ k p ih =>
    have s := h.pos
    rw [← Nat.add_assoc,← Nat.add_assoc,Q_next,Q_next,d_next _ (by omega : 0 < j+k),
      d_next _ (by omega : 0 < i+k),u_next,u_next,ih.1]
    exact ⟨rfl,by linear_combination 2 * Q c (i+k) * ih.2.1,
      by linear_combination 2 * Q c (i+k) * ih.2.2⟩

public lemma cc : critical (j-1) (c:ℂ) = -critical (i-1) (c:ℂ) := by
  rw [crit_d _ h.positive,crit_d _ h.pos,h.equal,Complex.ofReal_neg]

public lemma early : ∀ k < j-1, critical k (c:ℂ) ≠ 0 := by
  intro k p
  rw [crit_Q,Complex.ofReal_ne_zero]
  exact h.nonzero _ (by omega) (by omega)

public lemma expand : |d c i| ≤ |d c j| := by
  have s := h.pos
  have t := h.lt
  have a := Transverse.terminal_expansion (by omega : i-1 < j-1) h.cc h.early
  have b := dyn_add (c:ℂ) (j-1) (j-i)
  rw [(state _ _ _).2.deriv,show j-i+(j-1)=j+(j-i)-1 by omega,
    ← coe_d,← coe_d] at b
  rw [show j-1-(i-1)=j-i by omega] at a
  have e := congrArg norm b
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs] at e
  have r : |d c j| ≤ |d c (j+(j-i))| := by
    rw [e]; exact le_mul_of_one_le_left (abs_nonneg _) a
  have v := congrArg abs (h.extend (by omega : 0 < j-i)).2.1
  rw [abs_mul,abs_neg,abs_mul,show i+(j-i)=j by omega] at v
  apply (mul_le_mul_iff_right₀ (abs_pos.mpr (h.dyn h.positive le_rfl))).mp
  exact (mul_le_mul_of_nonneg_right r (abs_nonneg _)).trans_eq v

public lemma simple : u c j + u c i ≠ 0 := by
  have a := Transverse.antipodal_simple (show critical (j-1) (c:ℂ)+critical (i-1) (c:ℂ)=0 by
    rw [h.cc,neg_add_cancel]) (Nat.sub_le_sub_right h.lt.le 1)
  rwa [crit_u _ h.positive,crit_u _ h.pos,← Complex.ofReal_add,Complex.ofReal_ne_zero] at a

public lemma never (l : k ≤ i) : Q c k ≠ Q c j := by
  intro e
  have s := h.lt
  have t := (h.extend (by omega : 0 < j-i)).1
  rw [show i+(j-i)=j by omega,← e] at t
  have b := advance e (j-i)
  have u := advance (b.trans t) (i-k)
  rw [show k+(j-i)+(i-k)=j by omega,show k+(i-k)=i by omega,h.equal] at u
  exact h.nonzero _ h.pos h.lt.le (neg_eq_self.mp u)

end Opposite

end RealBounds

end
end MandelbrotArea.Periods.Renorm
