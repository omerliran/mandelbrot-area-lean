module

public import MandelbrotArea.FaberPullGrowth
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
# Two endpoint estimates on general disks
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


public lemma from_frame (m : z ∈ ball w R) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ frame w R u = z ∧ ‖u‖ = dist z w / R := by
  have p := (dist_nonneg (x:=z) (y:=w)).trans_lt (mem_ball.mp m)
  have h : ‖(z-w)/(R:ℂ)‖ = dist z w / R := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,dist_eq_norm]
  refine ⟨(z-w)/(R:ℂ),?_,?_,h⟩
  · rw [h,div_lt_one p]
    exact m
  rw [frame,mul_div_cancel₀ _ (by exact_mod_cast p.ne'),add_sub_cancel]

public lemma reverse_growth (d : AnalyticOnNhd ℂ g (ball w R)) (e : InjOn g (ball w R))
    (m : z ∈ ball w R) :
    dist (g w) (g z) ≤ 2* (‖deriv g z‖*R) / (1-dist z w/R)^2 := by
  have p := dist_nonneg.trans_lt (mem_ball.mp m)
  obtain ⟨u,t,k,b⟩ := from_frame m
  obtain ⟨a,q⟩ := framed d e p
  have h := reverse_unit a q t
  rwa [comp_apply,comp_apply,frame_norm d p (mem_ball_zero_iff.mpr t),k,
    show frame w R 0 = w by simp [frame],b] at h

public lemma forward_growth (d : AnalyticOnNhd ℂ g (ball w R)) (e : InjOn g (ball w R))
    (m : dist z w < R/2) :
    dist (g z) (g w) ≤ 4*‖deriv g w‖*dist z w := by
  have l := dist_nonneg (x:=z) (y:=w)
  have p : 0 < R := by linarith
  obtain ⟨u,t,k,b⟩ := from_frame (mem_ball.mpr (show dist z w < R by linarith))
  obtain ⟨a,q⟩ := framed d e p
  have h := Univalent.growth a q t
  rw [comp_apply,comp_apply,frame_norm d p (mem_ball_self one_pos),k,
    show frame w R 0 = w by simp [frame],b] at h
  have s : 1/2 ≤ 1-dist z w/R := by
    linarith only [(div_lt_iff₀ p).mpr (show dist z w < 1/2 * R by linarith only [m])]
  rw [dist_eq_norm]
  refine h.trans ?_
  calc
    _ ≤ ‖deriv g w‖*R*(dist z w/R)/(1/2:ℝ)^2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) s 2)
    _ = _ := by field_simp;ring
end
end MandelbrotArea.Faber.Pull
