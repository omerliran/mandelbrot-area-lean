module

public import MandelbrotArea.RescaleCircuitCoverage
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.AbsMax

/-!
# Circles about a nearest center that meet the initial disk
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

namespace Circuit
open Span.Branch Powers
variable {C L : ℝ} {S : Set ℂ}

public lemma fills (p : 0 < r) (t : sphere a r ⊆ S) : a ∈ solid S := by
  intro f h B _ u
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    h.diffContOnCl (fun _ v ↦ u _ (t (frontier_ball_subset_sphere v)))
    (subset_closure (mem_ball_self p))

public lemma attached (p : 0 < d) (u : dist c a = d) (b : r ≤ d) (q : 0 < r) :
    IsPreconnected (closedBall c (d-r) ∪ sphere a r) := by
  have j : 0 ≤ 1-r/d := sub_nonneg.mpr ((div_le_one p).mpr b)
  apply IsPreconnected.union (AffineMap.lineMap a c (r/d)) _ _
    Metric.isPreconnected_closedBall (isPreconnected_sphere (by simp) a r)
  · rw [mem_closedBall,dist_lineMap_right,Real.norm_of_nonneg j,dist_comm,u,sub_mul,
      div_mul_cancel₀ _ p.ne',one_mul]
  rw [mem_sphere,dist_lineMap_left,Real.norm_of_nonneg (by positivity),dist_comm,u,
    div_mul_cancel₀ _ p.ne']

public lemma circle_at (l : i ≤ n+1) (p : 0 < D) (u : dist c a = proximity c n) (k : 8*D ≤ r)
    (b : r ≤ proximity c n) (h : 2*proximity c n ≤ L*D)
    (q : ∀ z ∈ sphere a r, clear z (8*D) i) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ c ∈ S ∧ S ⊆ closedBall c (L*D) ∧
      (∀ z ∈ S, clear z (8*D) i) ∧ a ∈ solid S := by
  let d := proximity c n
  have t : 0 < r := by linarith only [p,k]
  have v := t.trans_le b
  refine ⟨closedBall c (d-r) ∪ sphere a r, (isCompact_closedBall _ _).union
    (isCompact_sphere _ _), attached v u b t, Or.inl (mem_closedBall_self (sub_nonneg.mpr b)),
    ?_,?_,fills t subset_union_right⟩
  · rintro z (w|w) <;> rw [mem_closedBall]
    · have y : dist z c ≤ proximity c n-r := mem_closedBall.mp w
      linarith only [y,t,v,h]
    linarith only [mem_sphere.mp w,u,h,b,dist_triangle z a c,dist_comm a c]
  rintro z (w|w)
  · intro x j t l₁
    have y : dist z c ≤ proximity c n-r := mem_closedBall.mp w
    exact gap_clear c n x (mem_ball.mpr (by
      linarith only [dist_triangle x z c,mem_ball.mp j,y,k])) t (l₁.trans_le l)
  exact q z w

public lemma circle (p : 0 < D) (u : dist c a = proximity c n) (k : 8*D ≤ r)
    (b : r ≤ proximity c n) (h : 2*proximity c n ≤ L*D)
    (q : ∀ z ∈ sphere a r, clear z (8*D) (n+1)) :
    ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ c ∈ S ∧ S ⊆ closedBall c (L*D) ∧
      (∀ z ∈ S, clear z (8*D) (n+1)) ∧ a ∈ solid S :=
  circle_at le_rfl p u k b h q

end Circuit

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
