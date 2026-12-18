module

public import MandelbrotArea.InvertedSheet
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
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Disk and half-plane coordinates for a local exclusion
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def cayley (z : ℂ) : ℂ := (1-z)/(1+z)

public lemma denom (l : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro e
  have f : z = -1 := by linear_combination e
  simp [f] at l

public lemma plus (p : 0 < z.re) : 1+z ≠ 0 := by
  intro e
  have f := congrArg Complex.re e
  simp at f
  linarith

public lemma right (l : ‖z‖ < 1) : 0 < (cayley z).re := by
  rw [cayley,Complex.div_re,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (denom l))
  have w := pow_lt_pow_left₀ l (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [Complex.sq_norm,Complex.normSq_apply] at w
  simp only [Complex.sub_re,Complex.one_re,Complex.add_re,Complex.add_im,Complex.one_im,
    Complex.sub_im]
  linarith

public lemma disk (p : 0 < z.re) : ‖cayley z‖ < 1 := by
  rw [cayley,norm_div,div_lt_one (norm_pos_iff.mpr (plus p))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.add_re,
    Complex.one_re,Complex.sub_im,Complex.one_im,Complex.add_im]
  linarith

public lemma twice (l : 1+z ≠ 0) : cayley (cayley z) = z := by
  have g : 1+(1-z)/(1+z) ≠ 0 := by
    rw [Ne,← mul_left_inj' l,zero_mul,add_mul,div_mul_cancel₀ _ l]
    rw [show 1*(1+z)+(1-z)=(2:ℂ) by ring]
    norm_num
  unfold cayley
  field_simp
  ring

public lemma ana (l : 1+z ≠ 0) : AnalyticAt ℂ cayley z :=
  (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) l

public lemma slope (l : 1+z ≠ 0) : HasDerivAt cayley (-2/(1+z)^2) z := by
  have v := ((hasDerivAt_const z (1:ℂ)).fun_sub (hasDerivAt_id' z)).fun_div
    ((hasDerivAt_const z (1:ℂ)).fun_add (hasDerivAt_id' z)) l
  unfold cayley
  convert v using 1
  ring

public lemma small (l : 1/2 ≤ r) (p : r < 1) (h : dist z (r:ℂ) < (1-r)/8) :
    ‖cayley z‖ ≤ 1-r := by
  have b : ‖1-(r:ℂ)‖ = 1-r := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have d : ‖1+(r:ℂ)‖ = 1+r := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [dist_eq_norm] at h
  have e := norm_add_le (1+z) ((r:ℂ)-z)
  rw [show 1+z+((r:ℂ)-z)=1+r by ring,d,norm_sub_rev (r:ℂ)] at e
  have f := norm_add_le (1-(r:ℂ)) ((r:ℂ)-z)
  rw [show 1-(r:ℂ)+((r:ℂ)-z)=1-z by ring,b,norm_sub_rev (r:ℂ)] at f
  have v : 9/8 ≤ ‖1+z‖ := by linarith
  rw [cayley,norm_div,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left v (sub_nonneg.mpr p.le)]

end
end MandelbrotArea.Univalent.Cut
