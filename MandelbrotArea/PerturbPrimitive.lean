module

public import MandelbrotArea.PerturbEarly
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Primitive separation and divisibility of all sufficiently deep periods
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

open Renorm Round
variable {W : ℝ}

namespace Deep
variable (h : Deep x n K R)
include h

public lemma holds (p : K < W) (j : ℕ) :
    (quad x)^[(n+1)*j] 0 ∈ ball (0:ℂ) (extent x n W) := by
  rw [iterate_mul]
  exact h.contains p j

public theorem divides (l : neededSpacing K W ≤ R) (d : 1024 ≤ W) (p : K < W)
    (t : ‖(quad x)^[j] 0‖ ≤ extent x n W) : n+1 ∣ j := by
  by_contra e
  have a : 0 < j%(n+1) := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero e)
  have m := h.avoid l d a (Nat.mod_lt _ (Nat.succ_pos _)) (h.holds p (j/(n+1)))
  rw [← iterate_add_apply,Nat.mod_add_div] at m
  exact m (mem_closedBall_zero_iff.mpr t)

public theorem primitive (a : Recurs x) (l : neededSpacing K W ≤ R)
    (d : 1024 ≤ W) (p : K < W) :
    Primitive x (n+1) (ball (0:ℂ) (extent x n W)) (output x n W) := by
  have r := h.round a d l
  have t := h.contains p
  have c : Continuous ((quad x)^[n+1]) :=
    continuous_iff_continuousAt.mpr fun z ↦ (iterate_entire x (n+1) z (mem_univ _)).continuousAt
  refine ⟨Nat.succ_lt_succ h.first,r,t,r.compact,r.connected c (iterate_open _ _) t,?_⟩
  rintro i j b y
  rw [disjoint_left]
  rintro _ ⟨v,hv,rfl⟩ ⟨w,hw,e⟩
  have q : (quad x)^[n+1-j+i] v = (quad x)^[n+1] w := by
    rw [iterate_add_apply,← e,← iterate_add_apply,Nat.sub_add_cancel y.le]
  have m := h.avoid l d (i:=n+1-j+i) (by omega) (by omega) (show
    v ∈ ball (0:ℂ) (extent x n W) from hv 0)
  rw [q] at m
  exact m (ball_subset_closedBall (hw 1))

public lemma later {S B : ℝ} (l : neededSpacing K W ≤ R) (d : 1024 ≤ W) (p : K < W)
    (y : Deep x i B S) (b : 1 ≤ S) (q : n < i) : n+1 ∣ i+1 := by
  apply h.divides l d p
  have v := y.earlier (n+1) (Nat.succ_pos _) q
  exact (le_mul_of_one_le_left y.pos.le b).trans (v.le.trans
    (le_mul_of_one_le_left h.pos.le (show 1 ≤ W by linarith)))

end Deep

end
end MandelbrotArea.Periods.Perturbation
