module

public import MandelbrotArea.PhaseFloor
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
# An analytic formula for the index of a Cantor diagonal
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

variable {F G H : ℝ → ℝ}

@[expose] public def smoothSquare (x : ℝ) := (2*x+1)^2 + Real.sin (π*x)^2

public lemma square_lower (x : ℝ) : 1/4 ≤ smoothSquare x := by
  have l := near_int x
  have q : (2*|x-↑(round x)|)^2 ≤ Real.sin (π*x)^2 :=
    (pow_le_pow_left₀ (by positivity) l 2).trans_eq (sq_abs _)
  rw [mul_pow,sq_abs] at q
  have t : (round x:ℤ) ≤ -1 ∨ 0 ≤ (round x:ℤ) := by omega
  have v : (↑(round x):ℝ) ≤ -1 ∨ 0 ≤ (↑(round x):ℝ) := by exact_mod_cast t
  unfold smoothSquare
  rcases le_total 0 ((2*x+1)^2 - 1/4) with h | h
  · nlinarith [sq_nonneg (Real.sin (π*x))]
  have a : -3/4 ≤ x := by nlinarith
  have b : x ≤ -1/4 := by nlinarith
  have m : 1/4 ≤ |x-↑(round x)| := by
    rw [le_abs]
    rcases v with v | v
    · left; linarith
    right; linarith
  have e : 1/2 ≤ |Real.sin (π*x)| := by linarith
  nlinarith [(pow_le_pow_left₀ (by norm_num) e 2).trans_eq (sq_abs _),sq_nonneg (2*x+1)]

@[expose] public def ramp (x : ℝ) := √(√(smoothSquare x)+1/4)-1/2
@[expose] public def shell (x : ℝ) := strip (ramp x)
@[expose] public def fstN (x : ℝ) := x-tri (shell x)
@[expose] public def sndN (x : ℝ) := shell x-fstN x

@[expose] public def Extension.smoothSquare (d : Extension F) :
    Extension (fun t ↦ AnalyticSum.smoothSquare (F t)) :=
  ((((constant 2 .two).mul d).add (constant 1 .one)).pow 2).add (d.angle.sin.pow 2)

@[expose] public def Extension.ramp (d : Extension F) :
    Extension (fun t ↦ AnalyticSum.ramp (F t)) :=
  ((((d.smoothSquare.root (fun _ ↦ square_lower _)).add (constant (1/4) .quarter)).root
    (fun _ ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)))).sub (constant (1/2) .half)

@[expose] public def Extension.shell (d : Extension F) :
    Extension (fun t ↦ AnalyticSum.shell (F t)) := d.ramp.strip

@[expose] public def Extension.fstN (d : Extension F) :
    Extension (fun t ↦ AnalyticSum.fstN (F t)) := d.sub d.shell.tri

@[expose] public def Extension.sndN (d : Extension F) :
    Extension (fun t ↦ AnalyticSum.sndN (F t)) := d.shell.sub d.fstN

public lemma ramp_spec (n : ℕ) : 0 < ramp n ∧ tri (ramp n) = (n:ℝ)+1/2 := by
  unfold ramp smoothSquare tri
  rw [mul_comm π,Real.sin_nat_mul_pi,zero_pow (by decide),add_zero,
    Real.sqrt_sq (by positivity)]
  have m := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*n+1+1/4)
  constructor <;> nlinarith [Real.sqrt_nonneg (2*(n:ℝ)+1+1/4)]

public lemma ramp_zero (n : ℕ) : Real.cos (π*tri (ramp n)) = 0 := by
  rw [(ramp_spec n).2,show π*((n:ℝ)+1/2) = (n:ℝ)*π+π/2 by ring,Real.cos_add_pi_div_two,
    Real.sin_nat_mul_pi,neg_zero]

end
end MandelbrotArea.AnalyticSum
