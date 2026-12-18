module

public import MandelbrotArea.ReverseGrowth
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
# Growth relative to any omitted value of a univalent function
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


public structure Sheet (f : ℂ → ℂ) : Prop where
  ana : AnalyticOnNhd ℂ f (ball 0 1)
  inj : InjOn f (ball 0 1)

@[expose] public def stretch (t : ℝ) := ((1+t)/(1-t))^2

public lemma stretch_pos (l : 0 ≤ t) (h : t < 1) : 0 < stretch t := by
  unfold stretch
  have := sub_pos.mpr h
  positivity

public lemma stretch_mono (l : 0 ≤ s) (u : s ≤ t) (h : t < 1) : stretch s ≤ stretch t := by
  unfold stretch
  apply pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

public lemma stretch_zero : stretch 0 = 1 := by norm_num [stretch]
public lemma stretch_third : stretch (1/3) = 4 := by norm_num [stretch]

namespace Sheet
variable (h : Sheet f)
include h

omit h in
public lemma no_point (m : p ∉ f '' ball 0 1) (t : ‖z‖ < 1) : f z ≠ p :=
  fun e ↦ m ⟨z,mem_ball_zero_iff.mpr t,e⟩

public lemma quarter (m : p ∉ f '' ball 0 1) : ‖deriv f 0‖ ≤ 4*dist (f 0) p := by
  have a : p ∉ ball (f 0) (‖deriv f 0‖/4) := fun t ↦ m (koebe_quarter h.ana h.inj t)
  rw [mem_ball,dist_comm,not_lt] at a
  linarith

public lemma increment (m : p ∉ f '' ball 0 1) (t : ‖z‖ < 1) :
    dist (f z) (f 0) ≤ (stretch ‖z‖ - 1) * dist (f 0) p := by
  rw [dist_eq_norm]
  apply (growth h.ana h.inj t).trans
  have d : 0 < 1-‖z‖ := by linarith
  unfold stretch
  rw [div_pow,div_le_iff₀ (by positivity)]
  have e := mul_le_mul_of_nonneg_right (h.quarter m) (norm_nonneg z)
  convert e using 1
  field_simp
  ring

public lemma outside (m : p ∉ f '' ball 0 1) (t : ‖z‖ < 1) :
    dist (f z) p ≤ stretch ‖z‖ * dist (f 0) p :=
  (dist_triangle (f z) (f 0) p).trans (by linarith [h.increment m t])

public lemma shifted (l : ‖z‖ < 1) : Sheet (f ∘ mobius z) := by
  have d : AnalyticOnNhd ℂ (mobius z) (ball 0 1) :=
    fun w hw ↦ (contDiffAt_mobius (n := ⊤) l (mem_ball_zero_iff.mp hw)).analyticAt
  exact ⟨fun w m ↦ (h.ana _ (mapsTo_mobius l m)).comp (d _ m),
    h.inj.comp (injOn_mobius l) (mapsTo_mobius l)⟩

public lemma opposite (m : p ∉ f '' ball 0 1) (t : ‖z‖ < 1) :
    dist (f 0) p ≤ stretch ‖z‖ * dist (f z) p := by
  have a : p ∉ (f ∘ mobius z) '' ball 0 1 := by
    rintro ⟨w,l,d⟩
    exact m ⟨_,mapsTo_mobius t l,d⟩
  simpa only [comp_apply,mobius_self,mobius_zero] using (h.shifted t).outside a t

end Sheet

public structure Slit (f : ℂ → ℂ) : Prop extends Sheet f where
  base : f 0 = 1
  omit_zero : 0 ∉ f '' ball 0 1

namespace Slit
variable (h : Slit f)
include h

public lemma up (t : ‖z‖ < 1) : ‖f z‖ ≤ stretch ‖z‖ := by
  simpa only [h.base,dist_zero_right,norm_one,mul_one] using h.outside h.omit_zero t

public lemma move (t : ‖z‖ < 1) : ‖f z-1‖ ≤ stretch ‖z‖ - 1 := by
  have e := h.increment h.omit_zero t
  rwa [h.base,dist_zero_right,norm_one,mul_one,dist_eq_norm] at e

end Slit

end
end MandelbrotArea.Univalent
