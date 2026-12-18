module

public import MandelbrotArea.DiskSquares
public import MandelbrotArea.HalfPlaneCut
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A pointed disk avoiding its center while approaching it radially
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g h F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

@[expose] public def reach (v z : ℂ) :=
  v * Complex.exp (((1-‖v‖:ℝ):ℂ) * (1-Cut.cayley z))

public lemma reach_ana (v : ℂ) : AnalyticOnNhd ℂ (reach v) disk := by
  intro z k
  exact analyticAt_const.mul (analyticAt_const.mul
    (analyticAt_const.sub (Cut.ana (Cut.denom (mem_ball_zero_iff.mp k))))).cexp

public lemma reach_zero (v : ℂ) : reach v 0 = v := by simp [reach,Cut.cayley]

public lemma reach_mem (a : ‖v‖ < 1) : MapsTo (reach v) disk disk := by
  intro z k
  rw [disk,mem_ball_zero_iff,reach,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,
    Complex.sub_re,Complex.one_re]
  have p := Cut.right (mem_ball_zero_iff.mp k)
  rw [← lt_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]
  have e := Real.add_one_le_exp (-((1-‖v‖)*(1-(Cut.cayley z).re)))
  linarith only [e,mul_pos (sub_pos.mpr a) p]

@[expose] public def step (v : ℂ) := (1-‖v‖)/128

public lemma step_bounds (a : ‖v‖ < 1) : 0 < step v ∧ step v ≤ 1/128 := by
  unfold step
  constructor <;> linarith [norm_nonneg v]

public lemma probe (a : ‖v‖ < 1) : ∃ z ∈ disk,
    ‖z‖ = 1-step v ∧ ‖reach v z‖ ≤ 1/128 := by
  obtain ⟨p,b⟩ := step_bounds a
  let z := ((step v-1:ℝ):ℂ)
  have j : ‖z‖ = 1-step v := by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith)]
    ring
  refine ⟨z,mem_ball_zero_iff.mpr (by rw [j]; linarith),j,?_⟩
  have t : (Cut.cayley z).re = (2-step v)/(step v) := by
    have h : Cut.cayley z = (((2-step v)/(step v):ℝ):ℂ) := by
      unfold z Cut.cayley
      push_cast
      rw [show 1+((step v:ℂ)-1)=(step v:ℂ) by ring]
      congr 1
      ring
    rw [h,Complex.ofReal_re]
  rw [reach,norm_mul,Complex.norm_exp,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re,t]
  have h : (1-‖v‖) * (1-(2-step v)/step v) ≤ -127 := by
    rw [show 1-‖v‖ = 128 * step v by unfold step; ring]
    field_simp
    linarith
  apply (mul_le_of_le_one_left (Real.exp_pos _).le a.le).trans
  refine (Real.exp_le_exp.mpr h).trans ?_
  rw [Real.exp_neg,one_div,inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
  linarith only [Real.add_one_le_exp 127]

public lemma near (s : Sheet f) (m : p ∉ f '' disk) (b : ‖x‖ ≤ 1/128) :
    16 * dist (f x) (f 0) ≤ dist (f 0) p := by
  have t := s.increment m (by linarith : ‖x‖ < 1)
  have l := stretch_mono (norm_nonneg _) b (by norm_num)
  unfold stretch at t
  norm_num [stretch] at l
  linarith only [t,mul_le_mul_of_nonneg_right l (dist_nonneg (x:=f 0) (y:=p)),
    dist_nonneg (x:=f 0) (y:=p)]

end
end MandelbrotArea.Univalent.Punctured
