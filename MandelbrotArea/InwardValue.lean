module

public import MandelbrotArea.SheetPacking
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
# Inward displacement one radial scale before a marked point
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public lemma inward_arg (v : ℂ) (l : ‖v‖ < 1) :
    mobius v (v*‖v‖) = v / ↑(1+‖v‖+‖v‖^2:ℝ) := by
  have p : 0 < 1+‖v‖+‖v‖^2 := by positivity
  have d := Complex.conj_mul' v
  have b : ((‖v‖:ℂ) - 1) ≠ 0 := by
    rw [sub_ne_zero,← Complex.ofReal_one,Ne,Complex.ofReal_inj]
    exact l.ne
  have w : (1:ℂ) - conj v * (v*‖v‖) = (1-(‖v‖:ℂ)) * ↑(1+‖v‖+‖v‖^2:ℝ) := by
    rw [← mul_assoc,d]
    push_cast
    ring
  rw [mobius_def,w,div_eq_div_iff
    (mul_ne_zero (by rwa [sub_ne_zero,ne_comm,← sub_ne_zero]) (Complex.ofReal_ne_zero.mpr p.ne'))
    (Complex.ofReal_ne_zero.mpr p.ne')]
  ring

public lemma inward_bound (l : ‖v‖ < 1) : ‖mobius v (v*‖v‖)‖ ≤ 1/2 := by
  have p : 0 < 1+‖v‖+‖v‖^2 := by positivity
  rw [inward_arg v l,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_le_iff₀ p]
  nlinarith

public lemma Sheet.moved_deriv (h : Sheet f) (l : ‖v‖ < 1) :
    ‖deriv (f ∘ mobius v) 0‖ = ‖deriv f v‖ * (1-‖v‖^2) := by
  have m := (contDiffAt_mobius (n := ⊤) l (show ‖(0:ℂ)‖ < 1 by simp)).analyticAt
  have a := (h.ana _ (mapsTo_mobius l (mem_ball_self one_pos))).differentiableAt
  rw [deriv_comp 0 a m.differentiableAt,mobius_zero,deriv_mobius_zero l,norm_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_neg (by nlinarith [norm_nonneg v])]
  ring

public lemma Sheet.inward (h : Sheet f) (l : ‖v‖ < 1) :
    dist (f (v*‖v‖)) (f v) ≤ 4*(1-‖v‖)*‖deriv f v‖ := by
  let z := mobius v (v*‖v‖)
  have e : ‖z‖ ≤ 1/2 := inward_bound l
  have b := h.shifted l
  have q := growth b.ana b.inj (show ‖z‖ < 1 by linarith)
  have u : ‖v*‖v‖‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg v]
  rw [comp_apply,comp_apply,mobius_zero,show mobius v z = v*‖v‖ from mobius_mobius l u,
    ← dist_eq_norm] at q
  have t : (1:ℝ)/4 ≤ (1-‖z‖)^2 := by nlinarith
  rw [le_div_iff₀ (by linarith : 0 < (1-‖z‖)^2)] at q
  have w := mul_le_mul_of_nonneg_left e (norm_nonneg (deriv (f ∘ mobius v) 0))
  rw [h.moved_deriv l] at w q
  linarith only [w,q,mul_le_mul_of_nonneg_left t
    (dist_nonneg (x:=f (v*‖v‖)) (y:=f v)),mul_nonneg (sq_nonneg (1-‖v‖))
      (norm_nonneg (deriv f v))]

end
end MandelbrotArea.Univalent
