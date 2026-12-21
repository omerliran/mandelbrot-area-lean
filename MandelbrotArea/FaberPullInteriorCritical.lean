module

public import MandelbrotArea.FaberPullDensityNull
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
# The critical point cannot belong to the interior
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate ENNReal

namespace MandelbrotArea.Faber.Pull
noncomputable section

open Periods (dyn critical critical_eq critical_bound Expanding)
open Periods.Renorm (iterate_entire)
open Periods.Renorm.Julia
open Periods.Renorm.Recurrence.Fatou
open Periods.Renorm.Recurrence
open Periods.Renorm.Tip (bounded_of)
open Harmonic Return Typical

variable {f g h : ℂ → ℂ} {n j k m i d l : ℕ}
  {z w b c x y a u v : ℂ} {R r s t δ ε : ℝ} {S U V : Set ℂ}


public lemma interior_deriv (h : x ∈ interior (body c)) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖deriv ((quad c)^[n]) x‖ ≤ B := by
  obtain ⟨r,p,k⟩ := Metric.isOpen_iff.mp isOpen_interior x h
  have q := closedBall_subset_ball (half_lt_self p) (x:=x)
  refine ⟨2/(r/2),by positivity,fun n ↦ ?_⟩
  have d : Differentiable ℂ ((quad c)^[n]) :=
    fun z ↦ (iterate_entire c n _ (mem_univ z)).differentiableAt
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos p) d.diffContOnCl
    (fun _ m ↦ interior_subset (k (q (sphere_subset_closedBall m))) n)

public lemma Regular.inverse_decay (a : Regular c) :
    Tendsto (fun n ↦ ‖(dyn c n)⁻¹‖) atTop (𝓝 0) := by
  have t := (a.cost_sum.tendsto_atTop_zero.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0)] at t
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) t
  rw [cost_sq]
  apply le_mul_of_one_le_left (norm_nonneg _)
  have d : 1 ≤ ((n:ℝ)+2)^4 := one_le_pow₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  linarith only [d]

public theorem critical_boundary (a : Regular c) : c ∉ interior (body c) := by
  intro h
  obtain ⟨B,b,m⟩ := interior_deriv h
  obtain ⟨j,l⟩ := (a.inverse_decay.eventually_lt_const (by positivity : 0 < B⁻¹)).exists
  rw [norm_inv] at l
  have g := inv_anti₀ (norm_pos_iff.mpr (a.ne j))
    (show ‖dyn c j‖ ≤ B by simpa only [dyn,(Periods.state _ _ _).2.deriv] using m j)
  exact l.not_ge g

public theorem zero_boundary (a : Regular c) : (0:ℂ) ∉ interior (body c) := by
  intro h
  apply critical_boundary a
  have d : quad c 0 ∈ interior (body c) := interior_forward h 1
  simpa [quad] using d

public lemma inside_nonzero (a : Regular c) (h : x ∈ interior (body c)) (n : ℕ) :
    0 < ‖(quad c)^[n] x‖ := by
  rw [norm_pos_iff]
  intro e
  apply zero_boundary a
  rw [← e]
  exact interior_forward h n
end
end MandelbrotArea.Faber.Pull
