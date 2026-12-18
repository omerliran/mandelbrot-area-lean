module

public import MandelbrotArea.SegmentCoverage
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
# One scalar from the marked inverse orbit

Multiply the signed distance of the parameter from the first
precritical mark by the square of the derivative of the marked
orbit. Every nonfinal value is minus one quarter of the next
squared derivative. The last value has the same slope at the
center as the forward return height.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

@[expose] public def profile (q i : ℕ) (t : ℝ) :=
  D q i t ^ 2 * (t - mark q i t)

@[expose] public def change (q i : ℕ) (t : ℝ) :=
  1 - v q i t + 2 * rate q i t * (t - mark q i t)

@[expose] public def turn (q i : ℕ) (t : ℝ) :=
  ∑ j ∈ Finset.range i, (acc q (j+1) t / mark q (j+1) t -
    (v q (j+1) t / mark q (j+1) t)^2)

@[expose] public def bend (q i : ℕ) (t : ℝ) :=
  4*rate q i t * (1 - v q i t) - acc q i t +
    2*(t - mark q i t)*(turn q i t + 2*(rate q i t)^2)

variable (h : Shadow t q z)
include h

public lemma next_square (l : i < q-1) : 4 * profile q i t = - D q (i+1) t^2 := by
  have p : 0 < q-(i+1) := by omega
  have b : q-(i+1)<q := by omega
  simp only [profile,D]
  rw [identify h (i:=i) (by omega),identify h (i:=i+1) (by omega),
    show q-i=q-(i+1)+1 by omega,h.next p b,realMap]
  ring

public lemma rate_turn (l : i < q) : HasDerivAt (rate q i) (turn q i t) t := by
  induction i with
  | zero =>
    rw [show rate q 0 = fun _ ↦ 0 from funext fun _ ↦ rate_zero q]
    simpa [turn] using hasDerivAt_const t (0:ℝ)
  | succ i ih =>
    have f := (acceleration h l).div (velocity h l) (mark_ne h (by omega))
    have e : rate q (i+1) = fun x ↦ rate q i x + v q (i+1) x / mark q (i+1) x :=
      funext fun _ ↦ rate_step _ _ _
    rw [e,turn,Finset.sum_range_succ]
    apply ((ih (by omega)).fun_add f).congr_deriv
    unfold turn
    have u := mark_ne h (i:=i) (by omega)
    field_simp

public theorem profile_deriv (l : i < q) :
    HasDerivAt (profile q i) (D q i t^2 * change q i t) t := by
  apply (((D_slope h l).fun_pow 2).fun_mul ((hasDerivAt_id' t).fun_sub (velocity h l))).congr_deriv
  simp only [change,Nat.cast_ofNat,Nat.reduceSub]
  ring

public theorem profile_second (l : i < q) :
    HasDerivAt (fun x ↦ D q i x^2 * change q i x) (D q i t^2 * bend q i t) t := by
  have j := ((acceleration h l).const_sub 1).fun_add
    (((rate_turn h l).const_mul 2).fun_mul ((hasDerivAt_id' t).fun_sub (velocity h l)))
  apply (((D_slope h l).fun_pow 2).fun_mul j).congr_deriv
  simp only [bend,Nat.cast_ofNat,Nat.reduceSub]
  ring

omit h in
public lemma profile_center (b : Hit a q) : profile q (q-1) a = 0 := by
  simp [profile,start (at_center b) b.pos]

omit h in
public lemma profile_slope (b : Hit a q) :
    D q (q-1) a^2 * change q (q-1) a = deriv (height q) a := by
  rw [← endpoint b]
  simp [change,slope,start (at_center b) b.pos]

omit h in
public theorem profile_start (w : Row c q) :
    -128 ≤ profile q (q-1) c := by
  obtain ⟨y,u,_⟩ := distinguished w
  have d : -profile q (q-1) c = phaseValue c (q-1) y := by
    have e : ‖(c:ℂ)-y‖ = y.re-c := by
      have l := sub_pos.mpr (u.right w)
      rw [norm_sub_rev,← u.value_real w,← Complex.ofReal_sub,Complex.norm_real,
        Real.norm_eq_abs,abs_of_pos l,Complex.ofReal_re]
    rw [phaseValue,e,profile,start u w.pos,← sq_abs (D q (q-1) c),D_abs u w.pos]
    unfold realWeight
    ring
  linarith [u.phase w]

end
end MandelbrotArea.Rigidity.Segment
