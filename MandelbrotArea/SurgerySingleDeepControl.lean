module

public import MandelbrotArea.SurgerySingleDeepExit
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A slope bound and a univalent disk at the later orbit point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


public structure Control (c : ℂ) (p m : ℕ) (A d : ℝ) : Prop where
  slope : min d (dist (critical p c) c)*‖dyn c p‖ ≤ 33554432*A*dist (critical p c) c
  disk : InjOn ((quad c)^[m]) (ball (critical p c) (d*‖dyn c p‖/(33554432*A)))

public lemma from_free (s : c ∉ attracting) (a : 0 < A) (b : 0 < d)
    (f : Free c (critical p c) m (d/8192*(‖dyn c (p+m)‖/A)/1024)) :
    Control c p m A d := by
  have t := norm_pos_iff.mpr (no_short_of_out s (p+m)).nonzero
  have v : 0 < d/8192*(‖dyn c (p+m)‖/A)/1024 := by positivity
  refine ⟨?_,Cascade.image_disk ?_ (f.inverse v)⟩
  · have u := f.floor v
    have y : 0 < ‖deriv ((quad c)^[m]) (critical p c)‖ := by
      rw [add_comm p,dyn_add,norm_mul] at t
      exact pos_of_mul_pos_left t (norm_nonneg _)
    rw [add_comm p,dyn_add,norm_mul] at u
    field_simp at u
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans
    linarith only [u]
  rw [add_comm p,dyn_add,norm_mul]
  exact le_of_eq (by ring)

public lemma from_separated (s : c ∉ attracting) (a : 0 < A) (b : 0 < d)
    (x : 0 < dist (critical p c) c) (w : Low c A (p+m))
    (t : Cascade.Separated c p m (d/4)) : Control c p m A d := by
  refine ⟨?_,?_⟩
  · let r := min d (dist (critical p c) c)
    have y : 0 < r := lt_min b x
    have k := (t.mono (show r/4 ≤ d/4 by unfold r;gcongr;exact min_le_left _ _)).derivative
      s a (by positivity) w (by linarith only [y,min_le_right d (dist (critical p c) c)])
    linarith only [k,mul_pos x a]
  apply (Cascade.injective s a (by positivity) w t.initial t.shifted).mono
  apply ball_subset_ball
  field_simp
  linarith only [norm_nonneg (dyn c p)]

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
