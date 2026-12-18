module

public import MandelbrotArea.OuterScale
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
# A self-map of the disk missing a prescribed disk near the boundary
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent.Cut
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


@[expose] public def cut (a : ℝ) (z : ℂ) := cayley (arc a (cayley z))

public lemma cayley_inj (e : cayley x = cayley y) (l : 1+x ≠ 0) (t : 1+y ≠ 0) : x = y :=
  (twice l).symm.trans ((congrArg cayley e).trans (twice t))

public lemma stays (b : 0 < 1-a^2) (l : ‖z‖ < 1) : ‖cut a z‖ < 1 :=
  disk (arc_right b (right l))

public lemma univalent (b : 0 < 1-a^2) : Sheet (cut a) := by
  constructor
  · intro z m
    have t := mem_ball_zero_iff.mp m
    exact (ana (plus (arc_right b (right t)))).comp (f:=arc a ∘ cayley)
      ((arc_ana b (right t)).comp (f:=cayley) (ana (denom t)))
  intro z m w p e
  have l := mem_ball_zero_iff.mp m
  have t := mem_ball_zero_iff.mp p
  exact cayley_inj (arc_inj b (right l) (right t) (cayley_inj e
    (plus (arc_right b (right l))) (plus (arc_right b (right t))))) (denom l) (denom t)

public lemma fixes (b : 0 < 1-a^2) : cut a 0 = 0 := by
  rw [cut,show cayley 0=1 by simp [cayley],arc_one b]
  simp [cayley]

public lemma cut_slope (b : 0 < 1-a^2) :
    HasDerivAt (cut a) (((1-a^2)/(1+a^2):ℝ):ℂ) 0 := by
  have h := slope (z:=0) (by norm_num)
  have e : cayley 0 = 1 := by simp [cayley]
  have s := arc_slope b
  rw [← e] at s
  have m := slope (z:=arc a (cayley 0)) (by rw [e,arc_one b]; norm_num)
  have t := m.comp 0 (s.comp 0 h)
  rw [e,arc_one b] at t
  change HasDerivAt (cayley ∘ (arc a ∘ cayley)) _ _
  convert t using 1
  ring

public lemma apart (b : 0 < 1-(1-r)^2) (l : 1/2 ≤ r) (p : r < 1)
    (u : ‖z‖ < 1) : (1-r)/8 ≤ dist (cut (1-r) z) (r:ℂ) := by
  by_contra! t
  have h := small l p t
  rw [cut,twice (plus (arc_right b (right u)))] at h
  exact (outer_large (scale_right b (right u)) _).not_ge h

/-- The retained conformal radius is at least one half. Its loss is at most
    twice the square of the original margin. -/
public structure Trim (v : ℂ) (f : ℂ → ℂ) : Prop where
  sheet : Sheet f
  zero : f 0 = 0
  into : MapsTo f (ball 0 1) (ball 0 1)
  avoids : ∀ z ∈ ball (0:ℂ) 1, (1-‖v‖)/8 ≤ dist (f z) v
  lower : 1/2 ≤ ‖deriv f 0‖
  upper : ‖deriv f 0‖ ≤ 1
  loss : 1 - ‖deriv f 0‖ ≤ 2*(1-‖v‖)^2

public theorem trim (l : 1/2 ≤ ‖v‖) (t : ‖v‖ < 1) : ∃ f, Trim v f := by
  have s : 0 < ‖v‖ := by linarith
  have e : (1-‖v‖)^2 ≤ 1/4 := by nlinarith
  have b : 0 < 1-(1-‖v‖)^2 := by linarith
  let u := v / (‖v‖:ℂ)
  have h : ‖u‖ = 1 := by
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg s.le,div_self s.ne']
  have j : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; norm_num)
  let f := fun z ↦ u*cut (1-‖v‖) z
  have d : ‖deriv f 0‖ = (1-(1-‖v‖)^2)/(1+(1-‖v‖)^2) := by
    rw [show deriv f 0 = _ from ((cut_slope b).const_mul u).deriv,norm_mul,h,one_mul,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine ⟨f,⟨fun z m ↦ analyticAt_const.mul ((univalent b).ana _ m),
    fun _ p _ q e ↦ (univalent b).inj p q (mul_left_cancel₀ j e)⟩,
    by simp [f,fixes b],?_,?_,?_,?_,?_⟩
  · intro z m
    rw [mem_ball_zero_iff,show f z = u*cut (1-‖v‖) z from rfl,norm_mul,h,one_mul]
    exact stays b (mem_ball_zero_iff.mp m)
  · intro z m
    have y : v = u * (‖v‖:ℂ) := (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr s.ne')).symm
    have w := apart b l t (mem_ball_zero_iff.mp m)
    rw [dist_eq_norm] at w ⊢
    rw [show f z-v = u*(cut (1-‖v‖) z-‖v‖) by rw [mul_sub,← y],norm_mul,h,one_mul]
    exact w
  · rw [d,le_div_iff₀ (by positivity)]
    linarith
  · rw [d,div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (1-‖v‖)]
  rw [d,sub_le_comm,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ((1-‖v‖)^2)]

end
end MandelbrotArea.Univalent.Cut
