module

public import MandelbrotArea.EqualPeriods
public import MandelbrotArea.SingleEstimate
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
Dividing out all the centers of one period

When the derivative is small, a nearby center accounts for the entire
loss through its own linear factor. The remaining factors each cost
at most twice the relative radius.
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

open Cluster
variable {G : ↑components} {I : Finset (↑components)} {d : ℝ}

namespace SamePeriod
variable (h : SamePeriod c R n q I)
include h

public lemma nonzero (t : x ∈ ball c R) (v : Cluster.block c (n+1) I x ≠ 0) :
    critical n x ≠ 0 := by
  classical
  intro e
  obtain ⟨G,m,w⟩ := (h.contact t le_rfl e).2
  apply v
  apply Finset.prod_eq_zero m
  change Cluster.piece c (n+1) G x = 0
  rw [Cluster.piece,h.same G m,Nat.div_self (Nat.succ_pos _),pow_one,w,sub_self,zero_div]

public theorem divide (s : c ∉ attracting) (u : Core c R r D L) (l : 0 ≤ L)
    (o : Outer c d I) (b : 1 ≤ B) (y : r ≤ B*d)
    (k : 0 < C) (v : x ∈ ball c r) (w : Cluster.block c (n+1) I x ≠ 0)
    (t : ∀ i < n, 1 ≤ C*‖critical i x‖*‖dyn x n‖) :
    ‖Cluster.block c (n+1) I x‖ ≤ (2*B)^q * allowance C L * ‖dyn x (n+1)‖ := by
  classical
  have f := (mem_ball.mp v).le.trans y
  have a := u.inside (ball_subset_closedBall v)
  have z := allowance_large k l
  have p : 0 < B := one_pos.trans_le b
  rcases le_total (allowance C L * ‖dyn x (n+1)‖) 1 with j|j
  · have g : dyn x n ≠ 0 := dyn_before_return (h.few.free x a)
    have e (y : ℝ) (r : y ≤ allowance C L) : y * ‖dyn x (n+1)‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_right r (norm_nonneg _)).trans j
    obtain ⟨G,m,t₀,q₀⟩ := small_center s g (h.nonzero a w) t k
      (e _ (by unfold allowance; linarith)) (e _ z)
    have f₀ : dist c (central G).val ≤ D*L := by
      linarith only [u.scale,mem_ball.mp v,q₀]
    have z₀ : dist x (central G).val ≤ D := by
      have v' := e (96*L) (by unfold allowance; linarith)
      linarith only [mul_le_mul_of_nonneg_right f₀ (norm_nonneg (dyn x (n+1))),
        mul_le_mul_of_nonneg_left v' u.pos.le,t₀]
    have f' := h.full G m.le (by
      linarith only [u.room,mem_ball.mp v,z₀,dist_triangle_left c (central G).val x])
    have a' : ‖Cluster.piece c (n+1) G x‖ ≤ allowance C L * ‖dyn x (n+1)‖ := by
      rw [piece_norm,m,Nat.div_self (Nat.succ_pos _),pow_one,div_le_iff₀ (center_dist_pos s G)]
      linarith only [t₀,mul_le_mul_of_nonneg_right z
        (mul_nonneg (center_dist_pos s G).le (norm_nonneg (dyn x (n+1)))),
        mul_nonneg (center_dist_pos s G).le (norm_nonneg (dyn x (n+1)))]
    have y' := mul_le_mul a' (h.growth (Finset.erase_subset G I) s o b f)
      (norm_nonneg _) ((norm_nonneg _).trans a')
    rw [Cluster.block,← Finset.mul_prod_erase I _ f',norm_mul]
    exact y'.trans_eq (by ring)
  rw [mul_assoc]
  exact (h.growth (Subset.rfl) s o b f).trans (le_mul_of_one_le_right (by positivity) j)

end SamePeriod

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
