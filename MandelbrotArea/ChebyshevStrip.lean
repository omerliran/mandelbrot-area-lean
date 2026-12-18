module

public import MandelbrotArea.BoundedLevels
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Thin strips near the Chebyshev parameter

The imaginary part of a bounded orbit at minus two obeys an
elementary contraction estimate read backwards. Compactness then
gives uniform control of every bounded point at nearby parameters.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Tip
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P K U V : Set ℂ}

open Expansion

public lemma identity (z : ℂ) :
    4-‖quad (-2) z‖^2 = (4-‖z‖^2)*‖z‖^2 - 8*z.im^2 ∧
    (quad (-2) z).im^2 = 4*(‖z‖^2-z.im^2)*z.im^2 := by
  simp only [quad,Complex.sq_norm,Complex.normSq_apply]
  norm_num [pow_two,Complex.mul_re,Complex.mul_im]
  constructor <;> ring

public lemma thin (k : ℕ) (h : bounded (-2) z) :
    z.im^2 ≤ (1/2:ℝ)^k * (4-‖z‖^2) := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero,one_mul]
    have k := (identity z).1
    have l : ‖quad (-2) z‖ ≤ 2 := h 1
    have u : 0 ≤ 4-‖quad (-2) z‖^2 := by nlinarith [norm_nonneg (quad (-2) z)]
    by_cases e : z = 0
    · simp [e]
    have v : 0 < ‖z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr e)
    apply le_of_mul_le_mul_right _ v
    nlinarith [mul_le_mul_of_nonneg_left (show ‖z‖^2 ≤ 4 by
      nlinarith [show ‖z‖ ≤ 2 from h 0,norm_nonneg z]) (sq_nonneg z.im)]
  | succ k ih =>
    have l : ‖quad (-2) z‖ ≤ 2 := h 1
    have u : 0 ≤ 4-‖quad (-2) z‖^2 := by nlinarith [norm_nonneg (quad (-2) z)]
    have t := (identity z).1
    have b : z.im^2 ≤ ‖z‖^2/2 := by nlinarith [sq_nonneg (‖z‖^2)]
    have r : (quad (-2) z).im^2 ≤ (1/2:ℝ)^k * (4-‖quad (-2) z‖^2) := ih (h.advance 1)
    by_cases e : z = 0
    · simp [e]
    have v : 0 < ‖z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr e)
    apply le_of_mul_le_mul_right _ v
    rw [pow_succ (1/2:ℝ) k]
    rw [t,(identity z).2] at r
    nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg z.im),
      mul_nonneg (show 0 ≤ (1/2:ℝ)^k by positivity) (sq_nonneg z.im)]

public theorem real (h : bounded (-2) z) : z.im = 0 := by
  have l := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const (4-‖z‖^2)
  rw [zero_mul] at l
  exact sq_eq_zero_iff.mp ((ge_of_tendsto l (Eventually.of_forall fun k ↦ thin k h)).antisymm
    (sq_nonneg _))

public lemma closed : IsClosed {a : ℂ × ℂ | bounded a.1 a.2} := by
  simp only [bounded,ofPred_forall]
  exact isClosed_iInter fun j ↦ isClosed_le (point_continuous _).norm continuous_const

public lemma nearby {W : Set (ℂ × ℂ)} (w : IsOpen W) (v : ∀ z, bounded (-2) z → ((-2:ℂ),z) ∈ W) :
    ∀ᶠ c in 𝓝 (-2:ℂ), ∀ y, bounded c y → (c,y) ∈ W := by
  let D := (closedBall (-2:ℂ) 1 ×ˢ closedBall (0:ℂ) 2) ∩
    {a : ℂ × ℂ | bounded a.1 a.2} ∩ Wᶜ
  have k : IsCompact D := (((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).inter_right closed).inter_right w.isClosed_compl
  have b : (-2:ℂ) ∉ Prod.fst '' D := by
    rintro ⟨⟨c,y⟩,⟨⟨_,h⟩,e⟩,t⟩
    change c = -2 at t
    subst c
    exact e (v y h)
  filter_upwards [closedBall_mem_nhds (-2:ℂ) one_pos,
    (k.image continuous_fst).isClosed.isOpen_compl.eventually_mem b] with c l d y hy
  by_contra t
  exact d ⟨(c,y),⟨⟨⟨l,mem_closedBall_zero_iff.mpr (hy 0)⟩,hy⟩,t⟩,rfl⟩

public lemma strip (p : 0 < r) :
    ∀ᶠ c in 𝓝 (-2:ℂ), ∀ y, bounded c y → |y.im| < r :=
  nearby (W := {a : ℂ × ℂ | |a.2.im| < r})
    (isOpen_lt (Complex.continuous_im.comp continuous_snd).abs continuous_const)
    (fun _ h ↦ by simpa [real h] using p)

end
end MandelbrotArea.Periods.Renorm.Tip
