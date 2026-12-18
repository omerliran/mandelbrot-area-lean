module

public import MandelbrotArea.SingleReturn
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Period doubling on the real line

Use the real family x ↦ t − x², conjugate by reflection to z² − t.
G is the signed return as a function of the square of its input.
The partial derivatives are defined by recurrences and then verified.
No differentiability assumption on a limit of returns is needed.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def G : ℕ → ℝ → ℝ → ℝ
  | 0, t, u => t-u
  | j+1, t, u => -G j t (G j t u ^ 2)

@[expose] public def p (j : ℕ) (t : ℝ) := G j t 0

/-- Negative spatial derivative in the squared input. -/
@[expose] public def m : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | j+1, t, u => 2 * G j t u * m j t u * m j t (G j t u ^ 2)

/-- Second spatial derivative. -/
@[expose] public def e : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j+1, t, u => 2 * G j t u * e j t u * m j t (G j t u ^ 2) +
      2 * m j t u ^ 2 * (m j t (G j t u ^ 2) - 2 * G j t u ^ 2 * e j t (G j t u ^ 2))

/-- Parameter derivative of the return. -/
@[expose] public def h : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | j+1, t, u => 2 * G j t u * m j t (G j t u ^ 2) * h j t u - h j t (G j t u ^ 2)

/-- Parameter derivative of m. -/
@[expose] public def l : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j+1, t, u => 2 * G j t u * (l j t u * m j t (G j t u ^ 2) +
      m j t u * l j t (G j t u ^ 2)) +
      2 * m j t u * h j t u * (m j t (G j t u ^ 2) - 2 * G j t u ^ 2 * e j t (G j t u ^ 2))

/-- Second parameter derivative of the return. -/
@[expose] public def k : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | j+1, t, u =>
      2 * G j t u * m j t (G j t u ^ 2) * k j t u - k j t (G j t u ^ 2) +
      4 * G j t u * l j t (G j t u ^ 2) * h j t u +
      2 * (m j t (G j t u ^ 2) - 2 * G j t u ^ 2 * e j t (G j t u ^ 2)) * h j t u ^ 2

@[expose] public def H (j : ℕ) (t : ℝ) := h j t 0

variable {f g : ℝ → ℝ} {a b x : ℝ}

public lemma G_deriv (j : ℕ) (df : HasDerivAt f a x) (dg : HasDerivAt g b x) :
    HasDerivAt (fun s ↦ G j (f s) (g s)) (h j (f x) (g x)*a - m j (f x) (g x)*b) x := by
  induction j generalizing g b with
  | zero => simpa only [G,h,m,one_mul] using df.fun_sub dg
  | succ j ih =>
    apply (ih ((ih dg).fun_pow 2)).neg.congr_deriv
    simp only [h,m,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

public lemma m_deriv (j : ℕ) (df : HasDerivAt f a x) (dg : HasDerivAt g b x) :
    HasDerivAt (fun s ↦ m j (f s) (g s)) (l j (f x) (g x)*a - e j (f x) (g x)*b) x := by
  induction j generalizing g b with
  | zero => simpa only [m,l,e,zero_mul,sub_zero] using hasDerivAt_const x (1:ℝ)
  | succ j ih =>
    have d := G_deriv j df dg
    apply (((d.const_mul 2).fun_mul (ih dg)).fun_mul (ih (d.fun_pow 2))).congr_deriv
    simp only [l,e,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

public lemma h_deriv (j : ℕ) (df : HasDerivAt f a x) (dg : HasDerivAt g b x) :
    HasDerivAt (fun s ↦ h j (f s) (g s)) (k j (f x) (g x)*a - l j (f x) (g x)*b) x := by
  induction j generalizing g b with
  | zero => simpa only [h,k,l,zero_mul,sub_zero] using hasDerivAt_const x (1:ℝ)
  | succ j ih =>
    have d := G_deriv j df dg
    apply ((((d.const_mul 2).fun_mul (m_deriv j df (d.fun_pow 2))).fun_mul (ih dg)).fun_sub
      (ih (d.fun_pow 2))).congr_deriv
    simp only [k,l,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring

public lemma G_space (j : ℕ) (t u : ℝ) : HasDerivAt (G j t) (-m j t u) u := by
  simpa using G_deriv j (hasDerivAt_const u t) (hasDerivAt_id' u)

public lemma m_space (j : ℕ) (t u : ℝ) : HasDerivAt (m j t) (-e j t u) u := by
  simpa using m_deriv j (hasDerivAt_const u t) (hasDerivAt_id' u)

public lemma h_space (j : ℕ) (t u : ℝ) : HasDerivAt (h j t) (-l j t u) u := by
  simpa using h_deriv j (hasDerivAt_const u t) (hasDerivAt_id' u)

public lemma p_deriv (j : ℕ) (t : ℝ) : HasDerivAt (p j) (H j t) t := by
  unfold p H
  simpa using G_deriv j (hasDerivAt_id' t) (hasDerivAt_const t 0)

public lemma H_deriv (j : ℕ) (t : ℝ) : HasDerivAt (H j) (k j t 0) t := by
  unfold H
  simpa using h_deriv j (hasDerivAt_id' t) (hasDerivAt_const t 0)

public lemma m_param (j : ℕ) (t u : ℝ) : HasDerivAt (fun s ↦ m j s u) (l j t u) t := by
  simpa using m_deriv j (hasDerivAt_id' t) (hasDerivAt_const t u)

public lemma p_next (j : ℕ) (t : ℝ) : p (j+1) t = -G j t (p j t ^ 2) := by rw [p,G,p]

public lemma H_next (j : ℕ) (t : ℝ) :
    H (j+1) t = 2*p j t*m j t (p j t^2)*H j t - h j t (p j t^2) := by rw [H,h,p,H]

end
end MandelbrotArea.Periods.Doubling
