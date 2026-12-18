module

public import MandelbrotArea.LocalCubicRateWalk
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
# Early visits on a surrounding set control the leftover part of a cycle
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.LocalCubic
noncomputable section

open Expansion Julia Envelope Recurrence Ramified.Landing.FullPull
variable {c x z y v : ℂ} {n q i j k l m N : ℕ}
variable {R r d b A B C D E T X Y : ℝ}

namespace Rate
variable {θ : ℝ} {g : ℂ → ℂ}

open Rescaling Rescaling.Span Schottky Punctures Punctures.Contacts
variable {a : ℂ} {L K : ℝ} {S : Set ℂ}

public lemma ratio (k : IsCompact S) (o : a ∈ solid S)
    (u : ∀ x ∈ solid S, critical i x ≠ 0)
    (h : ∀ x ∈ S, 16*‖critical n x‖ ≤ ‖critical i x‖) :
    16*‖critical n a‖ ≤ ‖critical i a‖ := by
  let f := fun x ↦ critical n x / critical i x
  have d (x) (t : x ∈ solid S) : AnalyticAt ℂ f x :=
    ((critical_entire n).analyticAt x).div ((critical_entire i).analyticAt x) (u _ t)
  have M : DiffContOnCl ℂ f (solid S) := by
    refine ⟨fun x t ↦ (d x t).differentiableAt.differentiableWithinAt,?_⟩
    rw [(Envelope.closed S).closure_eq]
    exact fun x t ↦ (d x t).continuousAt.continuousWithinAt
  have v (x) (t : x ∈ solid S) : ‖f x‖ ≤ 1/16 ↔ 16*‖critical n x‖ ≤ ‖critical i x‖ := by
    unfold f
    rw [norm_div,div_le_div_iff₀ (norm_pos_iff.mpr (u x t)) (by norm_num),one_mul,mul_comm]
  apply (v _ o).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Envelope.compact k).isBounded M _
    (subset_closure o)
  intro z t
  have j := Envelope.rim k.isClosed t
  exact (v z (Envelope.subset S j)).mpr (h z j)

public lemma remainder (k : IsCompact S) (o : a ∈ solid S)
    (e : critical m a = 0) (X : ∀ x ∈ solid S, ∀ j < m, critical j x ≠ 0)
    (u : 0 < q) (w : ∀ x ∈ S, Delayed x n q) :
    1 ≤ 4096*(q:ℝ)^3*‖dyn a ((n+1)%(m+1))‖ := by
  have b : 1 ≤ (q:ℝ) := by exact_mod_cast u
  rcases Nat.eq_zero_or_pos ((n+1)%(m+1)) with v|v
  · rw [v,show dyn a 0 = 1 from rfl,norm_one,mul_one]
    linarith only [one_le_pow₀ b (n:=3)]
  obtain ⟨i,y⟩ := Nat.exists_eq_succ_of_ne_zero v.ne'
  have j := Nat.mod_lt (n+1) (Nat.succ_pos m)
  have t := Nat.mod_le (n+1) (m+1)
  have h := Circuit.remainder e (n+1)
  rw [y] at j t ⊢
  rw [y,zero_start,zero_start] at h
  have g : NoShort a m := by
    obtain ⟨H,rfl,l⟩ := Sublevel.exact_center (show FirstHit a m from ⟨e,X _ o⟩)
    have f := before H (Dirichlet.center_in H)
    rwa [l,Nat.add_sub_cancel] at f
  have z : Delayed a i q := by
    intro b d
    have f := (Nat.le_mul_of_pos_left _ u).trans_lt d
    rw [h]
    exact ratio k o (fun x r ↦ X x r b (by omega))
      (fun x r ↦ w x r b (d.trans_le t))
  simpa only [speed_one] using z.lower u (safe_one (g.weaken (by omega)))

end Rate

end
end MandelbrotArea.Periods.Renorm.Visits.LocalCubic
