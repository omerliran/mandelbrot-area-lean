module

public import MandelbrotArea.BoxIntegral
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
# Removing the regular part from a rectangle integral
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

open MeasureTheory
variable {c : ℝ}

@[expose] public def box (a b : ℝ) := {z : ℂ | z.re ∈ Icc a b ∧ |z.im| ≤ 1}

public lemma box_mem (h : a < c) (j : c < b) : box a b ∈ 𝓝 (c:ℂ) := by
  have t := Complex.continuous_re.continuousAt (x:=(c:ℂ))
  have u := Complex.continuous_im.continuousAt (x:=(c:ℂ))
  have p : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z.re ∈ Icc a b := t (Icc_mem_nhds h j)
  have q : ∀ᶠ z : ℂ in 𝓝 (c:ℂ), z.im ∈ Icc (-1) 1 :=
    u (Icc_mem_nhds (by simp) (by simp))
  exact (p.and q).mono (fun _ v ↦ ⟨v.1,abs_le.mpr v.2⟩)

public lemma rect_zero (h : a ≤ b) (d : DifferentiableOn ℂ f (box a b)) :
    rect f a b = 0 := by
  have m : DifferentiableOn ℂ f
      (uIcc (pt a (-1)).re (pt b 1).re ×ℂ uIcc (pt a (-1)).im (pt b 1).im) := by
    rw [pt_re,pt_re,pt_im,pt_im,uIcc_of_le h,uIcc_of_le (by norm_num)]
    exact d.mono (fun _ t ↦ ⟨(Complex.mem_reProdIm.mp t).1,
      abs_le.mpr (Complex.mem_reProdIm.mp t).2⟩)
  have q := Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ _ _ m
  rw [pt_re,pt_re,pt_im,pt_im] at q
  exact q

public lemma split_line {γ : ℝ → ℂ} (d : ContinuousOn g (box a b))
    (e : ∀ z ∈ box a b, z ≠ (c:ℂ) → f z = g z + w * simple c z)
    (k : Continuous γ) (m : ∀ y ∈ uIcc s t, γ y ∈ box a b ∧ γ y ≠ (c:ℂ)) :
    (∫ y in s..t, f (γ y)) = (∫ y in s..t, g (γ y)) + w * ∫ y in s..t, simple c (γ y) := by
  have q : IntervalIntegrable (fun y ↦ g (γ y)) volume s t :=
    (d.comp k.continuousOn (fun y l ↦ (m y l).1)).intervalIntegrable
  have r : IntervalIntegrable (fun y ↦ w * simple c (γ y)) volume s t :=
    (continuousOn_const.mul (continuousOn_const.div (k.sub continuous_const).continuousOn
      (fun y l ↦ sub_ne_zero.mpr (m y l).2))).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_add q r]
  exact intervalIntegral.integral_congr (fun y l ↦ e _ (m y l).1 (m y l).2)

public lemma remove_regular (h : a < c) (j : c < b) (d : DifferentiableOn ℂ g (box a b))
    (e : ∀ z ∈ box a b, z ≠ (c:ℂ) → f z = g z + w * simple c z) :
    rect f a b = w * (2*π*I) := by
  have l (y : ℝ) (m : |y| = 1) :
      across f a b y = across g a b y + w * across (simple c) a b y := by
    apply split_line d.continuousOn e (pt_horiz y)
    intro t q
    rw [uIcc_of_le (h.trans j).le] at q
    refine ⟨⟨by rwa [pt_re],by rw [pt_im,m]⟩,?_⟩
    intro t
    have a := congrArg Complex.im t
    simp only [pt_im,Complex.ofReal_im] at a
    simp [a] at m
  have r (x : ℝ) (p : x ∈ Icc a b) (v : x ≠ c) :
      vertical f x = vertical g x + w * vertical (simple c) x := by
    unfold vertical
    rw [split_line d.continuousOn e (pt_vert x)]
    · ring
    intro t q
    rw [uIcc_of_le (by norm_num)] at q
    refine ⟨⟨by rwa [pt_re],by rw [pt_im]; exact abs_le.mpr q⟩,?_⟩
    exact fun y ↦ v (by simpa only [pt_re,Complex.ofReal_re] using congrArg Complex.re y)
  rw [← rect_simple h j,← zero_add (w * _),← rect_zero (h.trans j).le d,rect,
    l _ (by norm_num),l _ (by norm_num),r b (right_mem_Icc.mpr (h.trans j).le) j.ne',
    r a (left_mem_Icc.mpr (h.trans j).le) h.ne]
  unfold rect
  ring

end
end MandelbrotArea.AnalyticSum
