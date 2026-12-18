module

public import MandelbrotArea.MobileExclusion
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A disk missing a symmetric pair along a finite orbit

After the affine change sending the two targets to zero and one,
the estimate for omitted values is uniform in the iterate.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity

@[expose] public def TwinDisk (c x v : ℂ) (R : ℝ) (n : ℕ) :=
  ∀ i ≤ n, ∀ z ∈ ball x R, ((quad c)^[i] z)^2 ≠ v^2

public theorem twin_of_buffer (e : (quad c)^[j] x = 0) (a : v^2+c = x)
    (b : ∀ k, j < k → k ≤ n → ∀ z, (quad c)^[k] z = 0 → R ≤ dist z x)
    (l : j+1+j ≤ n) : TwinDisk c x v R j := by
  intro i u z h t
  apply (mem_ball.mp h).not_ge
  apply b (j+1+i) (by omega) (by omega)
  rw [iterate_add_apply,iterate_succ_apply,quad,t,a,e]

public lemma TwinDisk.local_bound (u : TwinDisk c x v R n) (p : 0 < R)
    (l : i ≤ n) (d : v ≠ 0) (b : 1 ≤ B)
    (h : ‖(quad c)^[i] x‖ + ‖v‖ ≤ B * (2*‖v‖)) (o : z ∈ ball x (safe R)) :
    ‖(quad c)^[i] z‖ ≤ (6*B^2+1)*‖v‖ := by
  let F := fun z ↦ ((quad c)^[i] z + v) / (2*v)
  have m : 2*v ≠ 0 := mul_ne_zero two_ne_zero d
  have a : AnalyticOnNhd ℂ F (ball x R) :=
    fun z _ ↦ ((iterate_entire c i z (mem_univ _)).add analyticAt_const).div analyticAt_const m
  have e (z) (r : z ∈ ball x R) : F z ≠ 0 := by
    apply div_ne_zero _ m
    intro g
    apply u i l z r
    rw [eq_neg_of_add_eq_zero_left g,neg_sq]
  have f (z) (r : z ∈ ball x R) : F z ≠ 1 := by
    intro g
    have j := (div_eq_one_iff_eq m).mp g
    rw [two_mul] at j
    exact u i l z r (congrArg (· ^ 2) (add_right_cancel j))
  have t := omitted_bound a p e f b (by
    rw [show F x = _ from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr m),norm_mul,Complex.norm_two]
    exact (norm_add_le _ _).trans h) o
  rw [show F z = _ from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr m),norm_mul,Complex.norm_two] at t
  have y := norm_sub_le ((quad c)^[i] z + v) v
  rw [add_sub_cancel_right] at y
  linarith only [y,t]

end
end MandelbrotArea.Periods.Renorm.Visits
