module

public import MandelbrotArea.LauricellaValue
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Local primitives by absolutely convergent generalized Lauricella series
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

open Metric

@[expose] public def scale (a : ι → ℕ) (c : ι → ℂ) (z : ℂ) (i : ι) := c i*z^a i

/-- A two-row generalized Lauricella value in which the integration
row is normalized by the constant 1/(h+1). -/
@[expose] public def integralSeries (h : ℕ) (a b : ι → ℕ) (u : ι → ℂ) :=
  ∑' d, term 1 b u d / ((h+dot a d : ℂ)+1)

@[expose] public def part (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) (z : ℂ) :=
  term 1 b c d / ((h+dot a d : ℂ)+1) * z^(h+dot a d + 1)

@[expose] public def primitive (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (z : ℂ) :=
  ∑' d, part h a b c d z

public lemma scale_term (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) (z : ℂ) :
    term 1 b (scale a c z) d = term 1 b c d * z^dot a d := by
  simp only [term,mon,scale,mul_pow,← pow_mul,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,dot,mul_assoc]

public theorem primitive_eq (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (z : ℂ) :
    primitive h a b c z = z^(h+1) * integralSeries h a b (scale a c z) := by
  unfold primitive integralSeries
  rw [← tsum_mul_left]
  exact tsum_congr fun d ↦ by rw [part,scale_term,pow_succ,pow_add,pow_succ]; ring

public lemma part_deriv (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) (z : ℂ) :
    HasDerivAt (part h a b c d) (z^h * term 1 b (scale a c z) d) z := by
  have hn : (h:ℂ) + dot a d + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (h+dot a d))
  convert! ((hasDerivAt_pow (h+dot a d+1) z).const_mul
    (term 1 b c d / ((h+dot a d:ℂ)+1))) using 1
  rw [scale_term,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_add,Nat.cast_one,pow_add]
  field_simp

public lemma part_bound (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ)
    {r : ℝ} (e : z ∈ ball (0:ℂ) r) :
    ‖z^h * term 1 b (scale a c z) d‖ ≤ r^h * ‖term 1 b (scale a c r) d‖ := by
  have p : ‖z‖ ≤ r := (mem_ball_zero_iff.mp e).le
  rw [scale_term,scale_term,norm_mul,norm_pow,norm_mul,norm_mul,norm_pow,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg ((norm_nonneg _).trans p)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) p _) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) p _) (norm_nonneg _)) (by positivity)
      (pow_nonneg ((norm_nonneg _).trans p) _)

public theorem primitive_deriv {r : ℝ} (e : Small b (scale a c r)) (p : z ∈ ball (0:ℂ) r)
    (h : ℕ) :
    HasDerivAt (primitive h a b c) (z^h * series 1 b (scale a c z)) z := by
  unfold series
  rw [← tsum_mul_left]
  have hr := (norm_nonneg _).trans_lt (mem_ball_zero_iff.mp p)
  exact hasDerivAt_tsum_of_isPreconnected ((e.absolute 1).mul_left (r^h)) isOpen_ball
    (convex_ball _ _).isPreconnected (fun d y _ ↦ part_deriv h a b c d y)
    (fun d y u ↦ part_bound h a b c d u) (mem_ball_self hr)
    (by simp [part]) p

end
end MandelbrotArea.Lauricella
