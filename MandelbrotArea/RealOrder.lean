module

public import MandelbrotArea.DyadicSatellite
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
# Recover signs and coarse bounds from absolute orbit ordering

The transformed critical heights are allowed to have either sign.
At each level we compare the first, second, and third returns. A
single normalized secant inequality bounds the next ratio.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

/-- The second return is closer to the critical point than either neighbor. -/
@[expose] public def Turns (t : ℝ) := ∀ j : ℕ,
  |p (j+1) t| < |p j t| ∧ |p (j+1) t| < |G j t (p (j+1) t^2)|

public structure Simple (j : ℕ) (t : ℝ) : Prop where
  pos : 0 < p j t
  slope : ∀ u ∈ segment j t, 0 < m j t u
  convex : ∀ u ∈ segment j t, 0 ≤ e j t u

public structure Bend (j : ℕ) (t : ℝ) : Prop extends Simple j t where
  flat : ∀ u ∈ segment j t, 2*u*e j t u ≤ m j t u

variable {j : ℕ} {t x y u : ℝ}

public lemma Shape.bending (d : Shape j t) : Bend j t :=
  ⟨⟨d.pos,d.slope,d.convex⟩,fun _ h ↦ sub_nonneg.mp (d.bend h)⟩

public lemma Turns.positive (h : Turns t) : 0 < t := by
  have a := (h 0).1
  simp only [p,G,sub_zero,abs_neg] at a
  by_contra! b
  rw [abs_of_nonpos b,abs_lt] at a
  linarith [a.1,sq_nonneg t]

public lemma advance_twice (j : ℕ) (t : ℝ) :
    p (j+2) t = G j t (G j t (p (j+1) t ^ 2)^2) := by rw [p_next (j+1),G,neg_neg]

namespace Simple

variable (d : Simple j t) (h : Turns t)
include d

public lemma G_anti : AntitoneOn (G j t) (segment j t) :=
  fall fun u hu ↦ ⟨_,G_space j t u,neg_nonpos.mpr (d.slope _ hu).le⟩

public lemma m_anti : AntitoneOn (m j t) (segment j t) :=
  fall fun u hu ↦ ⟨_,m_space j t u,neg_nonpos.mpr (d.convex _ hu)⟩

public lemma unit_height (x : ℝ) : p j t*F j t x = G j t (p j t ^ 2*x) :=
  mul_div_cancel₀ _ d.pos.ne'

public lemma ratio_eq : p j t*ratio j t = p (j+1) t :=
  mul_div_cancel₀ _ d.pos.ne'

private lemma slope_unit (x : ℝ) : HasDerivAt (F j t) (-V j t x) x := by
  apply (((G_space j t _).comp x ((hasDerivAt_id' x).const_mul (p j t ^ 2))).div_const _).congr_deriv
  have q := d.pos
  unfold V
  field_simp

public lemma secant (a : x ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) (l : x ≤ y) :
    (1-F j t y)*x ≤ (1-F j t x)*y := by
  have anti : AntitoneOn (V j t) (Icc (0:ℝ) 1) :=
    fun _ hx _ hy m ↦ mul_le_mul_of_nonneg_left
      (d.m_anti (scale_mem _ _ hx) (scale_mem _ _ hy)
        (mul_le_mul_of_nonneg_left m (sq_nonneg _))) d.pos.le
  have s : AntitoneOn (fun z ↦ F j t z + V j t x*z) (Icc 0 x) := by
    apply fall
    intro z hz
    have g := anti (Icc_subset_Icc_right a.2 hz) a hz.2
    exact ⟨_,(d.slope_unit z).fun_add ((hasDerivAt_id' z).const_mul _),by linarith⟩
  have r : MonotoneOn (fun z ↦ F j t z + V j t x*z) (Icc x y) := by
    apply rise
    intro z hz
    have g := anti a (Icc_subset_Icc a.1 b.2 hz) hz.1
    exact ⟨_,(d.slope_unit z).fun_add ((hasDerivAt_id' z).const_mul _),by linarith⟩
  have u := s (left_mem_Icc.mpr a.1) (right_mem_Icc.mpr a.1) a.1
  have v := r (left_mem_Icc.mpr l) (right_mem_Icc.mpr l) l
  dsimp at u v
  rw [show F j t 0 = 1 by rw [F,mul_zero,show G j t 0 = p j t from rfl,div_self d.pos.ne']] at u
  linarith [mul_le_mul_of_nonneg_right u (sub_nonneg.mpr l),mul_le_mul_of_nonneg_right v a.1]

include h

omit d in
public lemma sub : segment (j+1) t ⊆ segment j t :=
  Icc_subset_Icc_right (by
    rw [← sq_abs,← sq_abs (p j t)]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j).1.le 2)

public lemma order (l : u ∈ segment (j+1) t) :
    |p (j+1) t| < G j t u ∧ G j t u ≤ p j t := by
  have b := sub (j := j) h finish
  have y : -p (j+1) t ≤ G j t (p (j+1) t^2) := by
    rw [show -p (j+1) t = G j t (p j t^2) by rw [p_next,neg_neg]]
    exact d.G_anti b finish b.2
  have c : 0 < G j t (p (j+1) t^2) := by
    by_contra! n
    have w := (h j).2
    rw [abs_of_nonpos n] at w
    linarith [le_abs_self (p (j+1) t)]
  have w := (h j).2
  rw [abs_of_pos c] at w
  exact ⟨w.trans_le (d.G_anti (sub h l) b l.2),d.G_anti start (sub h l) l.1⟩

public lemma lands (l : u ∈ segment (j+1) t) : G j t u^2 ∈ segment j t := by
  obtain ⟨a,b⟩ := d.order h l
  exact ⟨sq_nonneg _,pow_le_pow_left₀ ((abs_nonneg _).trans a.le) b 2⟩

public lemma sign : 0 < p (j+1) t := by
  have s := d.lands h finish
  have g := d.G_anti s finish s.2
  rw [← advance_twice] at g
  have w := (h (j+1)).1
  by_contra! u
  rw [abs_of_nonpos u,abs_lt] at w
  linarith [w.2,p_next j t]

public lemma head : ratio j t ∈ Ioo (0:ℝ) 1 := by
  have z := (h j).1
  rw [abs_of_pos (d.sign h),abs_of_pos d.pos] at z
  exact ⟨div_pos (d.sign h) d.pos,(div_lt_one d.pos).mpr z⟩

public lemma ratio_input : ratio j t ^ 2 ∈ Icc (0:ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (d.head h).1.le (d.head h).2.le⟩

public lemma third : F j t (ratio j t ^ 2) ∈ Ioc (ratio j t) 1 := by
  obtain ⟨a,b⟩ := d.order h finish
  rw [abs_of_pos (d.sign h)] at a
  constructor
  · apply (mul_lt_mul_iff_right₀ d.pos).mp
    rwa [d.ratio_eq,d.unit_height,← mul_pow,d.ratio_eq]
  · apply (mul_le_mul_iff_right₀ d.pos).mp
    rwa [d.unit_height,← mul_pow,d.ratio_eq,mul_one]

public lemma drop : F j t (ratio j t ^ 2) ≤ 1-(1+ratio j t)*ratio j t^2 := by
  have a := d.secant (d.ratio_input h) (right_mem_Icc.mpr zero_le_one) (d.ratio_input h).2
  rw [Shape.at_one] at a
  linarith

public theorem cutoff : ratio j t < 545/1000 := by
  have l := (d.third h).1.trans_le (d.drop h)
  by_contra! g
  have a := pow_le_pow_left₀ (by norm_num) g 2
  linarith [mul_le_mul_of_nonneg_left a (d.head h).1.le]

public lemma twice :
    F j t (F j t (ratio j t^2)^2) = ratio j t * ratio (j+1) t := by
  apply (mul_right_inj' d.pos.ne').mp
  rw [d.unit_height,← mul_pow,d.unit_height,← mul_pow,d.ratio_eq,← advance_twice,
    ← mul_assoc,d.ratio_eq,ratio,mul_div_cancel₀]
  exact (d.sign h).ne'

end Simple

end
end MandelbrotArea.Periods.Doubling
