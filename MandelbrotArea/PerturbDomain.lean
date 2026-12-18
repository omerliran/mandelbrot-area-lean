module

public import MandelbrotArea.PerturbRound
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
# A round quadratic-like restriction with a large outer disk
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

open Renorm

namespace Round
@[expose] public def extent (x : ℂ) (n : ℕ) (W : ℝ) :=
  W*‖(quad x)^[n+1] 0‖

@[expose] public def output (x : ℂ) (n : ℕ) (W : ℝ) :=
  coreMap plain x n '' ball 0 ((extent x n W)^2)

@[expose] public def neededSpacing (K W : ℝ) := 256*W^2*K+2

public lemma entire (x : ℂ) (n : ℕ) (z : ℂ) : AnalyticAt ℂ (coreMap plain x n) z :=
  (iterate_entire x n _ (mem_univ _)).comp (analyticAt_id.add analyticAt_const)

public lemma at_zero (x : ℂ) (n : ℕ) :
    coreMap plain x n 0 = (quad x)^[n+1] 0 := core_origin plain x n

public lemma small_eq (x : ℂ) (n : ℕ) :
    (fun z ↦ coreMap plain x n (z^2)) = (quad x)^[n+1] := funext (core_sq plain x n)

end Round

open Round

namespace Deep
variable {W : ℝ} (h : Deep x n K R)
include h

public lemma large_inj (l : neededSpacing K W ≤ R) :
    InjOn (coreMap plain x n) (closedBall 0 (64*(extent x n W)^2)) := by
  obtain ⟨g,b⟩ := h.inverse (L:=256*W^2*K+1) (by have := h.lower;positivity)
    (by unfold neededSpacing at l;linarith)
  have m (z : ℂ) (p : z ∈ closedBall (0:ℂ) (64*(extent x n W)^2)) :
      g (coreMap plain x n z) = z := by
    apply b.right
    rw [core_plain]
    have q := h.pos
    have v := mul_le_mul_of_nonneg_left h.derivative
      (by positivity : 0 ≤ 256*W^2*‖(quad x)^[n+1] 0‖)
    calc
      _ ≤ 4*(64*(extent x n W)^2)*‖dyn x n‖ := by gcongr;exact mem_closedBall_zero_iff.mp p
      _ < _ := by unfold extent;linarith only [v,q]
  exact fun _ p _ t y ↦ (m _ p).symm.trans ((congrArg g y).trans (m _ t))

public lemma inner_inj (l : neededSpacing K W ≤ R) :
    InjOn (coreMap plain x n) (closedBall 0 ((extent x n W)^2)) :=
  (h.large_inj l).mono (closedBall_subset_closedBall (by linarith [sq_nonneg (extent x n W)]))

public lemma space (a : Recurs x) (d : 1024 ≤ W) (l : neededSpacing K W ≤ R) :
    closedBall 0 (extent x n (W^2/512)) ⊆ output x n W := by
  have s : 2 ≤ R := (show 2 ≤ neededSpacing K W by
    unfold neededSpacing;have := h.lower;exact le_add_of_nonneg_left (by positivity)).trans l
  have k := koebe_quarter' (f:=coreMap plain x n)
    (r:=(extent x n W)^2) (fun z _ ↦ entire x n z)
    ((h.inner_inj l).mono ball_subset_closedBall)
  rw [at_zero,core_plain] at k
  apply Subset.trans _ k
  intro z hz
  rw [mem_ball]
  have p := h.pos
  have u := h.floor a s
  have t := mul_le_mul_of_nonneg_left u
    (by positivity : 0 ≤ W^2*‖(quad x)^[n+1] 0‖)
  have q : 512 < W^2 := by nlinarith
  refine (dist_triangle z 0 _).trans_lt ?_
  rw [dist_zero_right,dist_zero_left]
  have b := mem_closedBall_zero_iff.mp hz
  unfold extent at b ⊢
  linarith only [b,t,mul_lt_mul_of_pos_right q p]

public theorem round (a : Recurs x) (d : 1024 ≤ W) (l : neededSpacing K W ≤ R) :
    QuadraticLike ((quad x)^[n+1]) (ball 0 (extent x n W)) (output x n W) := by
  have v : 0 < extent x n W := mul_pos (by linarith) h.pos
  rw [← small_eq]
  exact Round.restriction v (entire x n) (h.inner_inj l)
    ((closedBall_subset_closedBall (mul_le_mul_of_nonneg_right
      (show W ≤ W^2/512 by nlinarith) h.pos.le)).trans (h.space a d l))

public lemma contains (p : K < W) :
    0 ∈ filled ((quad x)^[n+1]) (ball 0 (extent x n W)) := by
  intro i
  rw [← iterate_mul,mem_ball_zero_iff]
  exact (h.multiples i).trans_lt (mul_lt_mul_of_pos_right p h.pos)

end Deep

end
end MandelbrotArea.Periods.Perturbation
