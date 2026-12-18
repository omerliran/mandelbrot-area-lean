module

public import MandelbrotArea.RecordCubic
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
# A one-sided bound which allows the next sum to change sign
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


public structure Cap (s x u : ℝ) : Prop where
  top : u ≤ 3/2
  neg : x < 0 → 4*(s+x) + 3*x ≤ 4*(s+x)*u
  floor : 0 ≤ x → -3 ≤ u
  side : 0 ≤ x → x^2 ≤ s → (x^2-s)*u ≤ x^2

public lemma Cap.one (p : 11/8 ≤ s) (x : ℝ) : Cap s x 1 :=
  ⟨by norm_num,(unit s x).neg,fun _ ↦ by norm_num,fun _ _ ↦ by linarith⟩

public lemma Cap.negative (h : Cap s x u) (a : x < 0) : Region s x u :=
  ⟨h.top,fun k ↦ False.elim (a.not_ge k),h.neg⟩

public lemma Cap.high (p : 11/8 ≤ s) (d : s ≤ 2) (e : y^2 = s+x)
    (k : x ≤ 2) (h : Cap s y u) : x*u ≤ y^2 := by
  rcases le_or_gt 0 y with b|b
  · rcases le_or_gt 0 x with a|a
    · linarith only [mul_le_mul_of_nonneg_left h.top a,k,e,p]
    have t := h.side b (by linarith)
    rwa [show y^2-s = x by linarith] at t
  exact upper_step p d e k (h.negative b)

/-- A single exceptional term can have either sign. Only a negative
successor requires the distance hypothesis. -/
public lemma Cap.bottom (h : Cap s y u) (p : 11/8 ≤ s)
    (e : y^2 = s+x) (a : 0 ≤ x) (v : y < 0 → u < 0 → (3/8)^2 ≤ s+y) :
    -(16/3)*|y| ≤ u := by
  have l : 1 ≤ |y| := by nlinarith [abs_nonneg y,sq_abs y]
  rcases le_or_gt 0 y with b|b
  · linarith [h.floor b]
  rcases le_or_gt 0 u with k|k
  · linarith
  rw [abs_of_neg b]
  linarith only [h.neg b,mul_le_mul_of_nonpos_right (v b k) k.le,v b k]

public lemma Cap.slope (h : Cap s y u) (p : 11/8 ≤ s)
    (e : y^2 = s+x) (a : 0 ≤ x) (v : y < 0 → u < 0 → (3/8)^2 ≤ s+y) :
    3*|y|-8*x ≤ 3*|y| * (1+x*u/(2*y^2)) := by
  have g := mul_le_mul_of_nonneg_left (h.bottom p e a v) a
  have m : 0 < |y| := abs_pos.mpr (by intro l;rw [l] at e;linarith)
  rw [← sq_abs y]
  field_simp
  linarith only [g]

public lemma Cap.prev (p : 11/8 ≤ s) (d : s ≤ 2) (e : y^2 = s+x)
    (k : x ≤ 2) (l : y ≠ 0) (h : Cap s y u)
    (v : 0 ≤ x → y < 0 → u < 0 → (3/8)^2 ≤ s+y) :
    Cap s x (1+x*u/(2*y^2)) := by
  have m : 0 < 2*y^2 := by positivity
  have z : 0 < 3*|y| := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · rw [← le_sub_iff_add_le',div_le_iff₀ m]
    linarith only [Cap.high p d e k h]
  · intro a
    rw [← e]
    field_simp
    linarith only [mul_le_mul_of_nonpos_left h.top a.le]
  · intro a
    apply le_of_mul_le_mul_left _ z
    refine le_trans ?_ (h.slope p e a (v a))
    have f : 2*x ≤ 3*|y| := by
      refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ z.le)
      rw [mul_pow,mul_pow,sq_abs]
      nlinarith only [a,p,k,e]
    linarith
  intro a b
  apply le_of_mul_le_mul_left _ z
  linarith only [cube_shift p d e a b,
    mul_le_mul_of_nonneg_left (h.slope p e a (v a)) (sub_nonneg.mpr b)]

public lemma Cap.pivot (h : Cap s y u) (p : 11/8 ≤ s) (k : x ≤ 2)
    (e : y^2 = s+x) (a : 0 ≤ x)
    (b : y < 0 → u < 0 → (3/8)^2 ≤ s+y ∧ x^2 ≤ s+y) :
    0 ≤ 1+x*u/(2*y^2) := by
  have m : 0 < 2*y^2 := by linarith
  rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ m]
  rcases le_or_gt 0 y with v|v
  · linarith only [k,p,e,mul_le_mul_of_nonneg_left (h.floor v) a]
  have f : y ≠ 0 := v.ne
  refine le_trans (b := -(2*y^2)) (by linarith) ?_
  rw [neg_le_iff_add_nonneg,add_comm]
  apply lower_step f (h.negative v) _ a
  intro _ _ l
  obtain ⟨j,g⟩ := b v l
  have u : 3*x ≤ 8*(s+y) := by nlinarith [sq_nonneg (x-3/8)]
  have w : y ≤ -1 := by nlinarith
  nlinarith only [u,mul_le_mul_of_nonneg_right w (by linarith : 0 ≤ s+y)]

end Records

end
end MandelbrotArea.Rigidity.Segment
