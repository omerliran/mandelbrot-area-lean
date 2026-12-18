module

public import MandelbrotArea.SineControl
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A strip with exponential spacing

The logarithm carries the pole in the nth cell to n. Exponential
spacing makes a fixed vertical shift small enough at every pole.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

@[expose] public def offset (k : ℕ) : ℝ :=
  3 + Real.log (100*((3*k+1).factorial:ℝ))

@[expose] public def pole (k n : ℕ) : ℝ := Real.exp (offset k+n)
@[expose] public def cut (k n : ℕ) : ℝ := Real.exp (offset k+n-1/2)
@[expose] public def coord (k : ℕ) (z : ℂ) := Complex.log z - (offset k:ℂ)
@[expose] public def wave (k : ℕ) (z : ℂ) := z * Complex.sin (π * coord k z)

public structure Cell (k n : ℕ) (z : ℂ) : Prop where
  left : cut k n ≤ z.re
  right : z.re ≤ cut k (n+1)
  height : |z.im| ≤ 1

public lemma cut_large (k n : ℕ) :
    100*((n:ℝ)+2)^(3*k+1) ≤ cut k n := by
  let m := 3*k+1
  have v := Real.pow_div_factorial_le_exp ((n:ℝ)+2) (by positivity) m
  have p : 0 < (m.factorial:ℝ) := by positivity
  have l := (div_le_iff₀ p).mp v
  calc
    _ ≤ Real.exp ((n:ℝ)+2) * (100*m.factorial) := by change 100*((n:ℝ)+2)^m ≤ _; linarith
    _ = Real.exp (n+2 + Real.log (100*(m.factorial:ℝ))) := by
      rw [Real.exp_add ((n:ℝ)+2),Real.exp_log (by positivity)]
    _ ≤ cut k n := by unfold cut offset m; rw [Real.exp_le_exp]; linarith

public lemma cut_big (k n : ℕ) : 100 ≤ cut k n := by
  have p : (1:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ p)).trans (cut_large k n)

public lemma cut_pos (k n : ℕ) : 0 < cut k n := Real.exp_pos _
public lemma pole_pos (k n : ℕ) : 0 < pole k n := Real.exp_pos _

public lemma pole_gaps (k n : ℕ) :
    cut k n + 1 ≤ pole k n ∧ pole k n + 1 ≤ cut k (n+1) := by
  have h := Real.add_one_le_exp (1/2)
  have e : pole k n = cut k n * Real.exp (1/2) := by
    rw [pole,cut,← Real.exp_add,sub_add_cancel]
  have f : cut k (n+1) = pole k n * Real.exp (1/2) := by
    rw [pole,cut,← Real.exp_add]
    push_cast
    congr 1
    ring
  have a : cut k n + 1 ≤ pole k n := by nlinarith [cut_big k n]
  exact ⟨a,by nlinarith [cut_big k n]⟩

public lemma pole_mem (k n : ℕ) : Cell k n (pole k n) :=
  ⟨by rw [Complex.ofReal_re]; linarith [(pole_gaps k n).1],
   by rw [Complex.ofReal_re]; linarith [(pole_gaps k n).2],by simp⟩

public lemma cut_increasing (k : ℕ) : StrictMono (cut k) := by
  apply strictMono_nat_of_lt_succ
  intro n
  linarith [pole_gaps k n]

public lemma cut_top (k : ℕ) : Tendsto (cut k) atTop atTop := by
  unfold cut
  simpa only [comp_def,sub_eq_add_neg] using Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right atTop (-(1/2:ℝ))
      (tendsto_atTop_add_const_left atTop (offset k) tendsto_natCast_atTop_atTop))

public lemma coord_pole (k n : ℕ) : coord k (pole k n) = n := by
  rw [coord,← Complex.ofReal_log (pole_pos k n).le,pole,Real.log_exp]
  push_cast
  ring

public lemma wave_pole (k n : ℕ) : wave k (pole k n) = 0 := by
  rw [wave,coord_pole,mul_comm (π:ℂ),← Complex.ofReal_natCast,← Complex.ofReal_mul,
    ← Complex.ofReal_sin,Real.sin_nat_mul_pi,Complex.ofReal_zero,mul_zero]

namespace Cell

variable (h : Cell k n z)
include h

public lemma large : 100*((n:ℝ)+2)^(3*k+1) ≤ z.re := (cut_large _ _).trans h.left
public lemma big : 100 ≤ z.re := (cut_big _ _).trans h.left
public lemma pos : 0 < z.re := (cut_pos _ _).trans_le h.left
public lemma ne : z ≠ 0 := fun e ↦ h.pos.ne (by rw [e,Complex.zero_re])

public lemma span : |Real.log z.re - offset k - n| ≤ 1/2 := by
  have a := Real.log_le_log (cut_pos _ _) h.left
  have b := Real.log_le_log h.pos h.right
  unfold cut at a b
  rw [Real.log_exp] at a b
  push_cast at b
  rw [abs_le]
  constructor <;> linarith

public lemma anchor : |Real.log z.re - offset k| ≤ (n:ℝ)+2 := by
  have v := abs_le.mp h.span
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

end Cell

end
end MandelbrotArea.AnalyticSum
