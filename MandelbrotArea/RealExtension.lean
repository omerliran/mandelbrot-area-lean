module

public import MandelbrotArea.Triple
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Monotone real extensions of the doubled returns

Record the intermediate intervals of monotonicity. This keeps every
squaring in the recursive construction on a strictly positive
interval. The same information will choose the complex inverse branches.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

public inductive Route (t : ℝ) : ℕ → ℝ → ℝ → Prop
  | base (L T : ℝ) : Route t 0 L T
  | next {j : ℕ} {A B L T : ℝ} (prior : Route t j A B)
      (sub : Icc L T ⊆ Icc A B)
      (pos : ∀ x ∈ Icc L T, 0 < G j t x)
      (outer : ∀ x ∈ Icc L T, G j t x^2 ∈ Icc A B) :
      Route t (j+1) L T

variable {j : ℕ} {t L T R x y z : ℝ}

namespace Route

variable (d : Route t j L T)
include d

public lemma regular (l : x ∈ Icc L T) : 0 < m j t x := by
  induction d generalizing x with
  | base => simp [m]
  | next prior sub pos outer ih =>
    rw [m]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pos _ l)) (ih (sub l))) (ih (outer _ l))

public lemma anti : StrictAntiOn (G j t) (Icc L T) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ ↦ (G_space j t x).continuousAt.continuousWithinAt)
  intro x hx
  rw [(G_space j t x).deriv]
  exact neg_neg_of_pos (d.regular (interior_subset hx))

public theorem triple (hx : x ∈ Icc L T) (hy : y ∈ Icc L T) (hz : z ∈ Icc L T)
    (o : Ordered x y z) :
    Triple x y z (G j t x) (G j t y) (G j t z) (m j t x) := by
  induction d generalizing x y z with
  | base =>
    unfold Triple
    simp only [G,m,sub_sub_sub_cancel_left,one_mul,abs_sub_comm x y,abs_sub_comm x z,
      abs_sub_comm y z]
    exact le_rfl
  | @next i A B L T prior sub pos outer ih =>
    have r := o.reverse prior.anti (sub hx) (sub hy) (sub hz)
    have b := r.square (pos _ hx) (pos _ hy) (pos _ hz)
    have v := (ih (sub hx) (sub hy) (sub hz) o).compose
      (r.quadratic (pos _ hx) (pos _ hy) (pos _ hz)) (mul_pos (by norm_num) (pos _ hx)) r
    have g := (v.compose (ih (outer _ hx) (outer _ hy) (outer _ hz) b)
      (prior.regular (outer _ hx)) b).neg
    rw [mul_comm (m i t x)] at g
    exact g

end Route

public structure Extension (t : ℝ) (j : ℕ) (L T R : ℝ) : Prop where
  route : Route t j L T
  left : L < 0
  right : p j t^2 < T
  at_left : G j t L = R
  at_right : G j t T = -R
  large : 9/4*p j t ≤ R
  innerL : -R^2 < L
  innerT : T < R^2

namespace Extension

variable (d : Extension t j L T R)
include d

public lemma total : L < T := d.left.trans ((sq_nonneg _).trans_lt d.right)

public lemma sub : segment j t ⊆ Icc L T := Icc_subset_Icc d.left.le d.right.le

public lemma root (b : -R < x) (a : x < R) :
    ∃ y ∈ Ioo L T, G j t y = x := by
  have c : Continuous (G j t) := continuous_iff_continuousAt.mpr fun y ↦
    (G_space j t y).continuousAt
  obtain ⟨y,k,e⟩ := intermediate_value_Icc' d.total.le c.continuousOn
    (show x ∈ Icc (G j t T) (G j t L) by rw [d.at_left,d.at_right]; exact ⟨b.le,a.le⟩)
  refine ⟨y,⟨k.1.lt_of_ne ?_,k.2.lt_of_ne ?_⟩,e⟩
  · intro w
    rw [← w,d.at_left] at e
    linarith
  · intro w
    rw [w,d.at_right] at e
    linarith

public lemma less (a : x ∈ Icc L T) (b : y ∈ Icc L T) (h : G j t y < G j t x) : x < y :=
  lt_of_not_ge fun k ↦ h.not_ge (d.route.anti.antitoneOn b a k)

end Extension

end
end MandelbrotArea.Periods.Doubling
