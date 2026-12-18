module

public import MandelbrotArea.ReturnCore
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
# Normalize the real input interval to the unit interval

F is the return in the squared input after scaling by its height,
V is the magnitude of its slope, and W the derivative of −V.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def F (j : ℕ) (t x : ℝ) := G j t (p j t ^ 2*x)/p j t

@[expose] public def V (j : ℕ) (t x : ℝ) := p j t * m j t (p j t ^ 2*x)

@[expose] public def W (j : ℕ) (t x : ℝ) := p j t ^ 3 * e j t (p j t ^ 2*x)

variable {j : ℕ} {t x y u : ℝ}

public lemma scale_mem (j : ℕ) (t : ℝ) (a : x ∈ Icc (0:ℝ) 1) :
    p j t ^ 2*x ∈ segment j t :=
  ⟨mul_nonneg (sq_nonneg _) a.1,mul_le_of_le_one_right (sq_nonneg _) a.2⟩

namespace Shape
variable (d : Shape j t)
include d

public lemma unit_in (a : u ∈ segment j t) : u/p j t ^ 2 ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg a.1 (sq_nonneg _),(div_le_one (sq_pos_of_pos d.pos)).mpr a.2⟩

public lemma unit_mul (u : ℝ) : p j t ^ 2*(u/p j t ^ 2) = u :=
  mul_div_cancel₀ _ (sq_pos_of_pos d.pos).ne'

public lemma F_deriv (x : ℝ) : HasDerivAt (F j t) (-V j t x) x := by
  apply (((G_space j t _).comp x ((hasDerivAt_id' x).const_mul (p j t ^ 2))).div_const _).congr_deriv
  have q := d.pos
  unfold V
  field_simp

omit d in
public lemma V_deriv (j : ℕ) (t x : ℝ) : HasDerivAt (V j t) (-W j t x) x := by
  apply (((m_space j t _).comp x ((hasDerivAt_id' x).const_mul (p j t ^ 2))).const_mul _).congr_deriv
  unfold W
  ring

public lemma unit_height (x : ℝ) : p j t*F j t x = G j t (p j t ^ 2*x) :=
  mul_div_cancel₀ _ d.pos.ne'

public lemma at_zero : F j t 0 = 1 := by
  rw [F,mul_zero,show G j t 0 = p j t from rfl,div_self d.pos.ne']

omit d in
public lemma at_one (j : ℕ) (t : ℝ) : F j t 1 = -ratio j t := by
  rw [F,ratio,p_next,mul_one,neg_div,neg_neg]

public lemma V_pos (a : x ∈ Icc (0:ℝ) 1) : 0 < V j t x :=
  mul_pos d.pos (d.slope _ (scale_mem _ _ a))

public lemma W_bound (a : x ∈ Icc (0:ℝ) 1) : W j t x ≤ 11/25 * V j t x := by
  rw [W,V]
  linarith [mul_le_mul_of_nonneg_left (d.curve _ (scale_mem _ _ a)) d.pos.le]

public lemma V_anti : AntitoneOn (V j t) (Icc (0:ℝ) 1) :=
  fun _ hx _ hy l ↦ mul_le_mul_of_nonneg_left
    (d.m_anti (scale_mem _ _ hx) (scale_mem _ _ hy)
      (mul_le_mul_of_nonneg_left l (sq_nonneg _))) d.pos.le

public lemma V_lip (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (l : x ≤ y) :
    V j t x - V j t y ≤ 11/25*V j t x*(y-x) := by
  have v : MonotoneOn (fun z ↦ V j t z + 11/25*V j t x*z) (Icc x y) := by
    apply rise
    intro z hz
    have h := Icc_subset_Icc a.1 b.2 hz
    exact ⟨_,(V_deriv j t z).fun_add ((hasDerivAt_id' z).const_mul _),
      by linarith [d.W_bound h,d.V_anti a h hz.1]⟩
  have k := v (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  dsimp at k
  linarith

public lemma V_drop (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (l : x ≤ y) :
    V j t x*((y-x)-11/50*(y-x)^2) ≤ F j t x - F j t y := by
  let Q := fun z ↦ F j t z + V j t x*((z-x)-11/50*(z-x)^2)
  have v : AntitoneOn Q (Icc x y) := by
    apply fall
    intro z hz
    have h := Icc_subset_Icc a.1 b.2 hz
    have k := (hasDerivAt_id' z).sub_const x
    refine ⟨_,(d.F_deriv z).fun_add
      ((k.fun_sub ((k.fun_pow 2).const_mul (11/50))).const_mul (V j t x)),?_⟩
    push_cast
    simp only [pow_one]
    linarith [d.V_lip a h hz.1]
  have k := v (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  simp only [Q,sub_self,zero_pow (show 2 ≠ 0 by decide),mul_zero,add_zero] at k
  linarith

public lemma V_reverse (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (l : x ≤ y) :
    F j t x - F j t y ≤ V j t y*(y-x) + 11/50*V j t x*(y-x)^2 := by
  let Q := fun z ↦ F j t z + V j t y*z - 11/50*V j t x*(y-z)^2
  have v : MonotoneOn Q (Icc x y) := by
    apply rise
    intro z hz
    have h := Icc_subset_Icc a.1 b.2 hz
    refine ⟨_,((d.F_deriv z).fun_add ((hasDerivAt_id' z).const_mul (V j t y))).fun_sub
      ((((hasDerivAt_id' z).const_sub y).fun_pow 2).const_mul (11/50*V j t x)),?_⟩
    push_cast
    simp only [pow_one]
    linarith [d.V_lip h b hz.2,mul_le_mul_of_nonneg_right (d.V_anti a h hz.1)
      (sub_nonneg.mpr hz.2)]
  have k := v (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  dsimp only [Q] at k
  linarith

end Shape

end
end MandelbrotArea.Periods.Doubling
