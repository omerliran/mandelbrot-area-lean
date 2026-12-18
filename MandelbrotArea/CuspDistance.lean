module

public import MandelbrotArea.FiniteAvoidance
public import MandelbrotArea.OmittedTransfer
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Lifts approaching different omitted points are separated
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g h F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

open Periods.Renorm.Visits Rigidity

public lemma separate (s : 0 < R) (a : AnalyticOnNhd ℂ F (ball x R))
    (l : ∀ z ∈ ball x R, F z ≠ p) (k : ∀ z ∈ ball x R, F z ≠ q)
    (b : p ≠ q) (d : 16 * dist (F x) p ≤ dist p q) (e : 16 * dist (F y) q ≤ dist q p) :
    safe R ≤ dist y x := by
  have t := dist_pos.mpr b
  let f := fun z ↦ (p-q)/(F z-q)
  have m : AnalyticOnNhd ℂ f (ball x R) := fun z h ↦
    analyticAt_const.div ((a _ h).sub analyticAt_const) (sub_ne_zero.mpr (k _ h))
  have u (z) (j : z ∈ ball x R) : f z ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr b) (sub_ne_zero.mpr (k _ j))
  have v (z) (j : z ∈ ball x R) : f z ≠ 1 := fun h ↦
    l _ j (sub_left_injective ((div_eq_one_iff_eq (sub_ne_zero.mpr (k _ j))).mp h).symm)
  have r (z) : ‖f z‖ = dist p q / dist (F z) q := by
    rw [show f z = (p-q)/(F z-q) from rfl,norm_div,← dist_eq_norm,← dist_eq_norm]
  have i : ‖f x‖ ≤ 2 := by
    rw [r,div_le_iff₀ (dist_pos.mpr (k _ (mem_ball_self s)))]
    linarith only [t,d,dist_triangle_left p q (F x),dist_comm p (F x)]
  by_contra! w
  have z := mem_ball.mpr w
  have c := omitted_bound m s u v (by norm_num : (1:ℝ) ≤ 2) i z
  rw [r,div_le_iff₀ (dist_pos.mpr (k _ (safe_sub s z)))] at c
  rw [dist_comm q] at e
  linarith only [c,e,t]

@[expose] public def width (x : ℂ) := (1-‖x‖)/1000000000

public lemma separate_inner (p₀ : p ≠ q) (a : AnalyticOnNhd ℂ F disk)
    (l : ∀ z ∈ ball (0:ℂ) r, F z ≠ p) (k : ∀ z ∈ ball (0:ℂ) r, F z ≠ q)
    (t : r < 1) (m : 1+‖x‖ ≤ 2*r)
    (d : 16 * dist (F x) p ≤ dist p q) (e : 16 * dist (F y) q ≤ dist q p) :
    2*width x ≤ dist x y := by
  have s : 0 < (1-‖x‖)/2 := by linarith
  have h : ball x ((1-‖x‖)/2) ⊆ ball (0:ℂ) r :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have b := separate s (a.mono (h.trans (ball_subset_ball t.le)))
    (fun _ v ↦ l _ (h v)) (fun _ v ↦ k _ (h v)) p₀ d e
  rw [dist_comm x]
  unfold width
  unfold safe at b
  linarith

end
end MandelbrotArea.Univalent.Punctured
