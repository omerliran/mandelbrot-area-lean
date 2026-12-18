module

public import MandelbrotArea.TransportCost
import Ray.Koebe.Gronwall
import Ray.Analytic.Analytic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Propagation of a signed linear approximation in the common disk
-/


open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section

open Renorm
variable {a z : ℂ} {n : ℕ} {r : ℝ} {f g p u v : ℂ → ℂ}

namespace Reciprocal

variable {i j m : ℕ} {c w x y b d : ℂ} {R B L A : ℝ}

open Renorm.Visits

namespace Translation

variable {T S : ℝ}

public lemma chain_regular (h : Chain a n f) (q : i ≤ n) : dyn a i ≠ 0 := by
  have k := (h.sheet q).regular
  rw [h.slope] at k
  exact left_ne_zero_of_mul k

public lemma small_step (h : Chain a n f) (q : i ≤ n)
    (l : ‖b‖ < T*‖deriv f 0‖) :
    3*‖b‖ < 3*T*weight a i*‖deriv (chart a f i) 0‖ := by
  have y := norm_pos_iff.mpr (chain_regular h q)
  rw [h.slope,norm_mul,weight,← mul_assoc,mul_assoc (3*T),inv_mul_cancel₀ y.ne',mul_one]
  linarith only [l]

@[expose] public def Near (a : ℂ) (T S : ℝ) (u : ℂ) (i : ℕ) (z : ℂ) :=
  ‖z - u * partialSum a i‖ ≤ 18*T^2*cost a S i

namespace Light
variable (P : Light a n T S)
include P

public lemma end_small : T*S ≤ 1/160 :=
  (mul_le_mul_of_nonneg_left P.upper P.delta.le).trans P.total

public lemma current (u : ‖w‖ < T) (p : i ≤ n+1) (v : Near a T S w i z) :
    ‖z‖ ≤ T*‖partialSum a i‖ + T*S/8 := by
  have y := norm_sub_norm_le z (w*partialSum a i)
  rw [norm_mul] at y
  linarith only [y,le_trans v (P.error p),
    mul_le_mul_of_nonneg_right u.le (norm_nonneg (partialSum a i))]

public lemma interior (u : ‖w‖ < T) (p : i ≤ n+1) (v : Near a T S w i z) :
    ‖z‖ ≤ 1/100 := by
  have g := (mul_le_mul_of_nonneg_left (partialSum_le (a:=a) p) P.delta.le).trans P.total
  linarith only [P.current u p v,g,P.end_small]

public theorem move (h : Chain a n f) (q : i ≤ n) (l : ‖b‖ < T*‖deriv f 0‖)
    (v : Near a T S (b/deriv f 0) i z) :
    ∃ x, Near a T S (b/deriv f 0) (i+1) x ∧
      chart a f i x = chart a f i z + b := by
  have u : ‖b/deriv f 0‖ < T := by
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr h.initial.regular)]
    exact l
  have e := P.interior u (Nat.le_succ_of_le q) v
  have j := weight_pos (chain_regular h le_rfl) q
  have k := P.delta
  have y : T*weight a i ≤ 1/160 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ k.le) P.total
    linarith only [add_weight (a:=a) q,norm_nonneg (partialSum a i)]
  obtain ⟨x,_,m,o⟩ := (h.sheet q).translate (by positivity) (small_step h q l)
    (z:=z) (by linarith only [e,y])
  refine ⟨x,?_,m⟩
  rw [h.slope,show b/(dyn a i*deriv f 0) = b/deriv f 0 * (dyn a i)⁻¹ by ring] at o
  rw [Near,partialSum_step,show x-b/deriv f 0*(partialSum a i+(dyn a i)⁻¹) =
    x-z-b/deriv f 0*(dyn a i)⁻¹ + (z-b/deriv f 0*partialSum a i) by ring]
  refine (norm_add_le _ _).trans ((add_le_add o v).trans ?_)
  have d := P.current u (Nat.le_succ_of_le q) v
  rw [cost_step]
  linarith only [mul_le_mul_of_nonneg_left d (mul_pos k j).le,
    mul_nonneg (sq_nonneg T) (mul_pos j P.slope).le]

end Light

end Translation

end Reciprocal

end
end MandelbrotArea.Periods.ReturnJet
