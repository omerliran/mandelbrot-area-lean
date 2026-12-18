module

public import MandelbrotArea.SingleRoute
public import MandelbrotArea.SmallDerivativeChart
public import MandelbrotArea.CubicQuotient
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
A uniform lower bound for the dynamic derivative away from one center

If the derivative is small, the center of the trapping component
must lie inside the original parameter disk. The uniqueness hypothesis
then identifies it.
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
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

@[expose] public def allowance (C L : ℝ) := 1000*(1+C+L)

public lemma allowance_large (k : 0 < C) (l : 0 ≤ L) : 192 ≤ allowance C L := by
  unfold allowance
  linarith only [k,l]

public theorem Core.unique (d : Core c R r D L) (s : c ∉ attracting)
    (u : Single c a R n) (l : 0 ≤ L) (k : 0 < C)
    (e : x ∈ ball c r) (v : x ≠ a)
    (t : ∀ i < n, 1 ≤ C*‖critical i x‖*‖dyn x n‖)
    (j : allowance C L * ‖dyn x (n+1)‖ ≤ 1) :
    dist x a ≤ 96 * dist c a * ‖dyn x (n+1)‖ := by
  have b := d.inside (ball_subset_closedBall e)
  have g : dyn x n ≠ 0 := dyn_before_return (u.free x b)
  have o : critical n x ≠ 0 := fun h ↦ v (u.only _ b h)
  have w (y : ℝ) (p : y ≤ allowance C L) : y * ‖dyn x (n+1)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans j
  obtain ⟨G,m,y,q⟩ := small_center s g o t k (w _ (by unfold allowance; linarith))
    (w _ (allowance_large k l))
  have p := w (96*L) (by unfold allowance; linarith)
  have f : dist c (central G).val ≤ D*L := by
    linarith only [d.scale,mem_ball.mp e,q]
  have z : dist x (central G).val ≤ D := by
    linarith only [mul_le_mul_of_nonneg_right f (norm_nonneg (dyn x (n+1))),
      mul_le_mul_of_nonneg_left p d.pos.le,y]
  have h : (central G).val ∈ ball c R := by
    rw [mem_ball,dist_comm]
    linarith only [d.room,mem_ball.mp e,z,dist_triangle_left c (central G).val x]
  have r := (central_hit G).hit
  rw [m,Nat.add_sub_cancel] at r
  rwa [u.only _ h r] at y

public theorem Core.lower (d : Core c R r D L) (s : c ∉ attracting)
    (u : Single c a R n) (l : 0 ≤ L) (k : 0 < C)
    (b : a ∈ closedBall c r) (e : x ∈ ball c r) (v : x ≠ a)
    (t : ∀ i < n, 1 ≤ C*‖critical i x‖*‖dyn x n‖) :
    dist x a ≤ 2 * r * allowance C L * ‖dyn x (n+1)‖ := by
  have p := mem_ball.mp e
  have q : dist c a ≤ r := by rwa [dist_comm,← mem_closedBall]
  have h := dist_nonneg.trans p.le
  rcases le_total (allowance C L * ‖dyn x (n+1)‖) 1 with j|j
  · apply (d.unique s u l k e v t j).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [q,h,mul_le_mul_of_nonneg_left (allowance_large k l) h]
  linarith only [dist_triangle x c a,p,q,mul_le_mul_of_nonneg_left j h]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
