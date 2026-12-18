module

public import MandelbrotArea.InwardValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Inverting at the common marked value

The marked value goes to infinity at the edge of the restricted
disk. Evaluation at an interior radius captures the derivative of
the larger disk at that same mark.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def turn (f : ℂ → ℂ) (c v : ℂ) (ρ : ℝ) (z : ℂ) :=
  (ρ:ℂ)/(f (v*z)-c)

public lemma inside_mark (h : Sheet f) (e : f v = c) (l : ‖v‖ < 1) (p : v ≠ 0)
    (t : ‖z‖ < 1) : f (v*z) ≠ c := by
  have d : ‖v*z‖ < ‖v‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr p) t
  intro a
  have r := h.inj (mem_ball_zero_iff.mpr (d.trans l)) (mem_ball_zero_iff.mpr l) (a.trans e.symm)
  exact d.ne (congrArg norm r)

public structure Mark (f : ℂ → ℂ) (c v : ℂ) (ρ : ℝ) : Prop where
  sheet : Sheet f
  pos : 0 < ρ
  ne : v ≠ 0
  lt : ‖v‖ < 1
  at_mark : f v = c

public lemma quotient_equal (b : z ≠ 0) (e : z/x = z/y) : x = y := by
  rw [div_eq_mul_inv,div_eq_mul_inv] at e
  exact inv_injective (mul_left_cancel₀ b e)

namespace Mark
variable (d : Mark f c v ρ)
include d

public lemma sub (m : z ∈ ball (0:ℂ) 1) : v*z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_mul]
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr d.ne) (mem_ball_zero_iff.mp m)).trans d.lt

public lemma sep (t : ‖z‖ < 1) : f (v*z)-c ≠ 0 :=
  sub_ne_zero.mpr (inside_mark d.sheet d.at_mark d.lt d.ne t)

public lemma turns : Sheet (turn f c v ρ) := by
  refine ⟨?_,?_⟩
  · intro z m
    have a : AnalyticAt ℂ (fun z ↦ v*z) z := analyticAt_const.mul analyticAt_id
    have b := (d.sheet.ana _ (d.sub m)).comp (f:=fun z ↦ v*z) a
    exact analyticAt_const.div (b.fun_sub analyticAt_const) (d.sep (mem_ball_zero_iff.mp m))
  intro z m w b t
  have a := quotient_equal (Complex.ofReal_ne_zero.mpr d.pos.ne') t
  exact mul_left_cancel₀ d.ne (d.sheet.inj (d.sub m) (d.sub b) (sub_left_injective a))

public lemma zero : 0 ∉ turn f c v ρ '' ball 0 1 := by
  rintro ⟨z,m,t⟩
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr d.pos.ne') (d.sep (mem_ball_zero_iff.mp m)) t

public lemma miss (a : x ∉ f '' ball 0 1) : (ρ:ℂ)/(x-c) ∉ turn f c v ρ '' ball 0 1 := by
  rintro ⟨z,m,t⟩
  have b := quotient_equal (Complex.ofReal_ne_zero.mpr d.pos.ne') t
  exact a ⟨_,d.sub m,sub_left_injective b⟩

public lemma size (h : ρ ≤ 2*dist (f 0) c) : ‖turn f c v ρ 0‖ ≤ 2 := by
  have a := d.sep (z:=0) (by simp)
  rw [mul_zero] at a
  rw [turn,mul_zero,norm_div,Complex.norm_real,Real.norm_of_nonneg d.pos.le,
    div_le_iff₀ (norm_pos_iff.mpr a),← dist_eq_norm]
  exact h

public lemma gross {W : ℝ} (large : 160*(1-‖v‖)*‖deriv f v‖ ≤ ρ)
    (u : 0 ≤ W) (k : 32*W*‖deriv f v‖ ≤ ρ*(1-‖v‖)) :
    ∃ t : ℝ, 1 ≤ t ∧ 40 ≤ ‖turn f c v ρ (clock t)‖ ∧
      2*W*t^2 ≤ ‖turn f c v ρ (clock t)‖ := by
  obtain ⟨a,e⟩ := clock_inv (norm_nonneg _) d.lt
  have q := d.sheet.inward d.lt
  rw [d.at_mark,dist_eq_norm] at q
  have p := sub_pos.mpr d.lt
  have b := norm_pos_iff.mpr (d.sep (show ‖(‖v‖:ℂ)‖ < 1 by simpa using d.lt))
  refine ⟨_,a,?_⟩
  rw [e,turn,norm_div,Complex.norm_real,Real.norm_of_nonneg d.pos.le,le_div_iff₀ b,
    le_div_iff₀ b]
  refine ⟨by linarith,?_⟩
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have t := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*W by positivity)
  have s := mul_le_mul_of_nonneg_left (show (1+‖v‖)^2 ≤ 4 by nlinarith [d.lt,norm_nonneg v])
    (show 0 ≤ 2*W*‖f (v*‖v‖)-c‖ by positivity)
  linarith only [s,t,mul_le_mul_of_nonneg_right k p.le]

end Mark

end
end MandelbrotArea.Univalent
