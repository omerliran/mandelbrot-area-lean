module

public import MandelbrotArea.RecordTrap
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
# An invariant range for the normalized sum on the right
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {s x y b u : ℝ}


/-- The upper bound is uniform. The lower bound is allowed to be large
and negative just before a close return. -/
public structure Region (s x u : ℝ) : Prop where
  top : u ≤ 3/2
  pos : 0 ≤ x → 0 ≤ u
  neg : x < 0 → 4*(s+x) + 3*x ≤ 4*(s+x)*u

public lemma unit (s x : ℝ) : Region s x 1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro p
  linarith

public lemma lower_parameter (w : Row c q) (v : t ∈ Icc c w.record.root) :
    -t ≤ 2 := by
  have e := critical_bound w.infinite.infinite.exceptional_mem.1 0
  rw [crit_Q,Q_next,Q_zero,Complex.norm_real,Real.norm_eq_abs] at e
  linarith [(abs_le.mp e).1,v.1]

public lemma mark_bound (h : Shadow t q z) (v : -t ≤ 2) (a : i < q) :
    |mark q i t| ≤ 2 := by
  induction i with
  | zero => norm_num [mark]
  | succ i ih =>
    have w := (abs_le.mp (ih (by omega))).2
    rw [mark_step h (by omega)] at w
    exact abs_le_of_sq_le_sq (by linarith) (by norm_num)

public lemma cubic (p : 11/8 ≤ s) (d : s ≤ 2) (e : 0 ≤ y) (k : y^2 ≤ s) :
    3*(s-y^2)*y ≤ 4*s*(s-y) := by
  have u : y ≤ 2 := by nlinarith
  have v : 0 ≤ 4*s+11/2-7*y := by nlinarith [sq_nonneg (y-1)]
  linarith only [u,mul_nonneg (sub_nonneg.mpr p) v,
    mul_nonneg (sq_nonneg (y-1)) (by linarith : 0 ≤ y+2)]

public lemma upper_step (p : 11/8 ≤ s) (d : s ≤ 2) (e : y^2 = s+x)
    (k : x ≤ 2) (h : Region s y u) : x*u ≤ y^2 := by
  rcases le_or_gt 0 x with a|a
  · linarith only [mul_le_mul_of_nonneg_left h.top a,k,e,p]
  rcases le_or_gt 0 y with b|b
  · exact (mul_nonpos_of_nonpos_of_nonneg a.le (h.pos b)).trans (sq_nonneg y)
  have f : (-y)^2 ≤ s := by rw [neg_sq];linarith
  have v := cubic p d (neg_nonneg.mpr b.le) f
  have z : 0 < 4*(s+y) := by nlinarith [sq_nonneg (y+1)]
  apply le_of_mul_le_mul_left _ z
  have i := mul_le_mul_of_nonpos_left (h.neg b) a.le
  rw [e]
  rw [neg_sq,e] at v
  linarith only [i,v]

public lemma lower_step (e : y ≠ 0)
    (h : Region s y u) (g : 0 ≤ x → y < 0 → u < 0 → 3*x ≤ 8*(-y)*(s+y))
    (a : 0 ≤ x) : 0 ≤ 2*y^2 + x*u := by
  rcases le_or_gt 0 u with k|k
  · exact add_nonneg (by positivity) (mul_nonneg a k)
  have b : y < 0 := lt_of_not_ge fun v ↦ k.not_ge (h.pos v)
  rcases a.eq_or_lt with j|j
  · rw [← j,zero_mul,add_zero]; positivity
  have v := g a b k
  have z : 0 < 4*(s+y) := by
    have w : 0 < 8*(-y)*(s+y) := lt_of_lt_of_le (by linarith) v
    linarith [pos_of_mul_pos_right w (by linarith)]
  apply nonneg_of_mul_nonneg_right _ z
  linarith only [mul_le_mul_of_nonneg_left (h.neg b) a,
    mul_le_mul_of_nonpos_left v b.le,mul_nonneg z.le a]

public lemma Region.prev (p : 11/8 ≤ s) (d : s ≤ 2) (e : y^2 = s+x)
    (k : x ≤ 2) (l : y ≠ 0) (h : Region s y u)
    (g : 0 ≤ x → y < 0 → u < 0 → 3*x ≤ 8*(-y)*(s+y)) :
    Region s x (1 + x*u/(2*y^2)) := by
  have m : 0 < 2*y^2 := by positivity
  refine ⟨?_,?_,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ m]
    linarith only [upper_step p d e k h]
  · intro a
    rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ m]
    linarith only [lower_step l h g a]
  intro a
  rw [← e]
  field_simp
  linarith only [mul_le_mul_of_nonpos_left h.top a.le]

public lemma Region.min (p : 11/8 ≤ s) (h : Region s x u)
    (e : y^2 = s+x) (g : |x| ≤ |y|) (l : y ≠ 0) : 0 ≤ u := by
  rcases le_or_gt 0 x with a|a
  · exact h.pos a
  have v : 0 < 4*(s+x) := by rw [← e];positivity
  apply nonneg_of_mul_nonneg_right _ v
  apply le_trans _ (h.neg a)
  rcases le_or_gt x (-(3/4)) with d|d
  · nlinarith [sq_le_sq.mpr g]
  linarith

end Records

end
end MandelbrotArea.Rigidity.Segment
