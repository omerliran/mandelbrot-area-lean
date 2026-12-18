module

public import MandelbrotArea.RescaleFactorLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Local holomorphic agreement of continuous precritical points
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Factor
open Ramified.Landing.FullPull.Gap Span.Barrier
variable {C L : ℝ} {S : Set ℂ}

public lemma agree (k : IsClosed S) (q : IsPreconnected S) (o : c ∈ S)
    (l : ∀ x ∈ S, ∀ i < n, critical i x ≠ 0)
    (u : ContinuousOn Y S) (v : ContinuousOn Z S)
    (h : ∀ x ∈ S, (quad x)^[n] (Y x) = 0)
    (g : ∀ x ∈ S, (quad x)^[n] (Z x) = 0)
    (p : Y c = Z c) : EqOn Y Z S := by
  induction n generalizing Y Z with
  | zero => exact fun x j ↦ (h x j).trans (g x j).symm
  | succ n ih =>
    have W := ih (Y:=fun x ↦ quad x (Y x)) (Z:=fun x ↦ quad x (Z x))
      (fun _ b _ d ↦ l _ b _ (d.trans (Nat.lt_succ_self n)))
      ((u.pow 2).add continuousOn_id) ((v.pow 2).add continuousOn_id)
      h g (by simp only [p])
    have T (x) (j : x ∈ S) : Y x = Z x ∨ Y x = -Z x :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (add_right_cancel (W j :
        Y x ^ 2 + x = Z x ^ 2 + x))
    have N (x) (j : x ∈ S) (r : Y x = Z x) (s : Y x = -Z x) : False := by
      have e : Y x = 0 := by linear_combination r / 2 + s / 2
      have b := h x j
      rw [e,zero_start] at b
      exact l x j _ (Nat.lt_succ_self _) b
    have A := isPreconnected_iff_subset_of_disjoint_closed.mp q _ _
      (k.isClosed_eq u v) (k.isClosed_eq u v.neg)
      (fun x j ↦ (T x j).imp (fun w ↦ ⟨j,w⟩) (fun w ↦ ⟨j,w⟩))
      (eq_empty_of_forall_notMem fun x m ↦ N x m.1 m.2.1.2 m.2.2.2)
    exact fun x j ↦ ((A.resolve_right (fun w ↦ N _ o p (w o).2)) j).2

public lemma local_pull (d : 0 < D) (b : D < R) (w : clear a R n)
    (v : Continuous Y) (h : ∀ z ∈ closedBall a D, (quad z)^[n] (Y z) = 0) :
    ∃ Z, Pull a R n Z ∧ EqOn Y Z (closedBall a D) := by
  obtain ⟨Z,g,o⟩ := moving w le_rfl (h _ (mem_closedBall_self d.le)) (d.trans b)
  have U := closedBall_subset_ball (x:=a) b
  exact ⟨Z,g,agree isClosed_closedBall (convex_closedBall a D).isPreconnected
    (mem_closedBall_self d.le) (fun _ t ↦ w _ (U t)) v.continuousOn
    (g.ana.continuousOn.mono U) h (fun _ j ↦ g.ends _ (U j)) o.symm⟩

public lemma analytic (h : ∀ z ∈ S, (quad z)^[n] (Y z) = 0) (v : Continuous Y)
    (e : ∀ z ∈ S, ∀ i < n, critical i z ≠ 0) :
    AnalyticOnNhd ℂ Y (interior S) := by
  intro a t
  obtain ⟨R,p,w⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp t)
  have k : R/2 < R := half_lt_self p
  obtain ⟨Z,g,j⟩ := local_pull (half_pos p) k (fun x m ↦ e _ (w m)) v
    (fun x m ↦ h _ (w (closedBall_subset_ball k m)))
  exact (g.ana _ (mem_ball_self p)).congr
    (j.symm.eventuallyEq_of_mem (closedBall_mem_nhds _ (half_pos p)))

end Factor

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
