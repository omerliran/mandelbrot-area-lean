module

public import MandelbrotArea.GapVelocityComparison
public import MandelbrotArea.RadicalCoverage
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Three scalar recurrences on a real inverse orbit
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- A second signed sum with first-order forcing. -/
@[expose] public def W (q : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | i+1 => fun t ↦ S q (i+1) t + W q i t / (2*mark q (i+1) t)

/-- Normalized second derivative of the square of the spatial derivative. -/
@[expose] public def C (q : ℕ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | i+1 => fun t ↦ C q i t +
      (W q i t + 3*S q i t*(1-v q i t)) / (2*mark q (i+1) t^2)

/-- Normalized second derivative after the final step. The expression
also makes sense at a center where the last radicand vanishes. -/
@[expose] public def E (q i : ℕ) (t : ℝ) :=
  W q i t + 3*S q i t*(1-v q i t) + 2*(mark q i t-t)*C q i t

public lemma mass (h : Shadow t q z) (p : i < q-1) :
    S q (i+1) t = S q i t + (1-v q i t)/(4*mark q (i+1) t^2) := by
  have m := mark_ne h p
  rw [back q i,U,v_step h p]
  field_simp
  ring

public theorem weight (h : Shadow t q z) (p : i < q) :
    W q i t = S q i t*(1-v q i t) + acc q i t/2 := by
  induction i with
  | zero => simp [W,S]
  | succ i ih =>
    have l : i < q-1 := by omega
    have m := mark_ne h l
    simp only [W]
    rw [ih (by omega),back q i,U,v_step h l,acc_step h l]
    field_simp
    ring

/-- The signed sum computes half of the change of the terminal
parameter derivative after multiplication by the spatial derivative. -/
public theorem force (h : Shadow t q z) (p : i < q) :
    HasDerivAt (fun u ↦ D q i u*(1-v q i u)) (-2*D q i t*W q i t) t := by
  convert (D_slope h p).fun_mul ((acceleration h p).const_sub 1) using 1
  rw [weight h p,S]
  ring

public theorem transfer_eq (h : Shadow t q z) (p : i < q) :
    transfer q i t = -2*(W q i t + S q i t*(1-v q i t)) := by
  rw [transfer,weight h p,S]
  ring

public lemma step (h : Shadow t q z) (p : i < q-1) :
    E q i t = 2*mark q (i+1) t^2 * C q (i+1) t := by
  have m := mark_ne h p
  rw [E,C,mark_step h p]
  field_simp
  ring

/-- The differential equation needed for the phase. -/
public theorem change (h : Shadow t q z) (p : i < q) :
    HasDerivAt (S q i) (4*S q i t^2 - C q i t) t := by
  induction i with
  | zero =>
    rw [show S q 0 = fun _ ↦ 0 by funext u;simp [S]]
    simpa [C] using hasDerivAt_const t (0:ℝ)
  | succ i ih =>
    have l : i < q-1 := by omega
    have m := mark_ne h l
    have d := (acceleration h p).div (velocity h p) m
    have e : S q (i+1) = fun u ↦ S q i u - (v q (i+1) u / mark q (i+1) u)/2 := by
      funext u
      rw [back q i,U];ring
    rw [e]
    convert (ih (by omega)).sub (d.div_const 2) using 1
    dsimp
    simp only [C]
    rw [weight h (i:=i) (by omega),v_step h l,acc_step h l]
    field_simp
    ring

@[expose] public def P (q i : ℕ) (t : ℝ) := D q i t^2 * (mark q i t-t)

@[expose] public def Y (q i : ℕ) (t : ℝ) :=
  D q i t^2 * (v q i t-1-4*S q i t*(mark q i t-t))

public theorem first (h : Shadow t q z) (p : i < q) : HasDerivAt (P q i) (Y q i t) t := by
  convert ((D_slope h p).fun_pow 2).fun_mul ((velocity h p).fun_sub (hasDerivAt_id' t)) using 1
  · rfl
  rw [Y,S]
  ring

public theorem second (h : Shadow t q z) (p : i < q) :
    HasDerivAt (Y q i) (2*D q i t^2*E q i t) t := by
  have e := ((change h p).const_mul 4).fun_mul ((velocity h p).fun_sub (hasDerivAt_id' t))
  convert ((D_slope h p).fun_pow 2).fun_mul (((acceleration h p).sub_const 1).fun_sub e) using 1
  · rfl
  rw [E,weight h p,S]
  ring

public theorem terminal (r : Hit a q) :
    P q (q-1) a = 0 ∧ Y q (q-1) a = -deriv (height q) a := by
  rw [P,Y,start (at_center r) r.pos,← endpoint r,slope,Complex.ofReal_re]
  constructor <;> ring

end Inverse

end
end MandelbrotArea.Rigidity.Segment
