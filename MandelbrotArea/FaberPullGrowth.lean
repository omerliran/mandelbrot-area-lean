module

public import MandelbrotArea.FaberTypicalTransverse
public import MandelbrotArea.KoebeGrowth
public import MandelbrotArea.FatouInverse
public import Ray.Analytic.Log
public import Ray.Koebe.Koebe
public import Ray.Schwarz.Mobius
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Koebe growth with the derivative measured at the far endpoint
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (Julia.body)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public lemma reverse_unit (d : AnalyticOnNhd ℂ g (ball 0 1)) (e : InjOn g (ball 0 1))
    (l : ‖z‖ < 1) :
    dist (g 0) (g z) ≤ 2*‖deriv g z‖/(1-‖z‖)^2 := by
  have a : AnalyticOnNhd ℂ (mobius z) (ball 0 1) :=
    fun w hw ↦ (contDiffAt_mobius (n:=⊤) l (mem_ball_zero_iff.mp hw)).analyticAt
  have h := Univalent.growth (f:=g ∘ mobius z)
    (fun w m ↦ (d _ (mapsTo_mobius l m)).comp (a _ m))
    (e.comp (injOn_mobius l) (mapsTo_mobius l)) l
  have v : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  rw [comp_apply,comp_apply,mobius_self,mobius_zero,
    deriv_comp _ (d _ (mapsTo_mobius l v)).differentiableAt (a _ v).differentiableAt,
    mobius_zero,deriv_mobius_zero l,norm_mul] at h
  rw [dist_eq_norm]
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have b : ‖(‖z‖:ℂ)^2-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),norm_one]
    nlinarith only [l,norm_nonneg z]
  calc
    _ ≤ ‖deriv g z‖*2*1 := by gcongr
    _ = _ := by ring

@[expose] public def frame (w : ℂ) (R : ℝ) (x : ℂ) := w + R*x

public lemma frame_maps (w : ℂ) (p : 0 < R) : MapsTo (frame w R) (ball 0 1) (ball w R) := by
  intro x m
  rw [mem_ball,frame,dist_eq_norm,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg p.le]
  exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp m)

public lemma frame_inj (w : ℂ) (p : 0 < R) : Injective (frame w R) :=
  fun _ _ e ↦ mul_left_cancel₀ (by exact_mod_cast p.ne' : (R:ℂ) ≠ 0) (add_left_cancel e)

public lemma frame_deriv (w z : ℂ) (R : ℝ) : HasDerivAt (frame w R) (R:ℂ) z := by
  simpa only [mul_one,frame] using! (((hasDerivAt_id' z).const_mul (R:ℂ)).const_add w)

public lemma framed (d : AnalyticOnNhd ℂ g (ball w R)) (e : InjOn g (ball w R))
    (p : 0 < R) : AnalyticOnNhd ℂ (g ∘ frame w R) (ball 0 1) ∧
      InjOn (g ∘ frame w R) (ball 0 1) := by
  refine ⟨fun z v ↦ (d _ (frame_maps w p v)).comp ?_,
    e.comp (frame_inj w p).injOn (frame_maps w p)⟩
  exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)

public lemma frame_norm (d : AnalyticOnNhd ℂ g (ball w R))
    (p : 0 < R) (m : z ∈ ball (0:ℂ) 1) :
    ‖deriv (g ∘ frame w R) z‖ = ‖deriv g (frame w R z)‖*R := by
  rw [deriv_comp _ (d _ (frame_maps w p m)).differentiableAt
    (frame_deriv _ _ _).differentiableAt,(frame_deriv _ _ _).deriv,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg p.le]
end
end MandelbrotArea.Faber.Pull
