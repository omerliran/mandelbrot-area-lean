module

public import MandelbrotArea.RadiusCounts
public import MandelbrotArea.SpacingCoverage
import Mathlib.Analysis.Complex.BorelCaratheodory
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exact criterion for relative disks using positive proportions of roots

Demanding a positive fraction of the row for all sufficiently high
periods and all preperiods is equivalent to an open disk meeting
the boundary. Even a single hit in one strictly preperiodic row
suffices for this simultaneous conclusion.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.CenterCount
noncomputable section

variable {a c x z : ℂ} {r R A B : ℝ} {n m k : ℕ}

open ReturnRatio

@[expose] public def Rich (x : ℂ) (r : ℝ) :=
  ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, ∀ k : ℕ, ∀ s : Finset ℂ,
    (∀ c ∈ ball x r, Exact k n c → c ∈ s) → β*2^(k+n) ≤ s.card

public theorem rich_iff : Rich x r ↔ (ball x r ∩ frontier M).Nonempty := by
  constructor
  · rintro ⟨β,u,h⟩
    obtain ⟨n,g⟩ := h.exists
    by_contra e
    have t := g 1 ∅ (fun c hc f ↦ (e ⟨c,hc,f.boundary one_pos⟩).elim)
    simp only [Finset.card_empty,Nat.cast_zero] at t
    exact (show 0 < β*2^(1+n) by positivity).not_ge t
  · rintro ⟨z,v,w⟩
    obtain ⟨d,p,u⟩ := Metric.isOpen_iff.mp isOpen_ball z v
    obtain ⟨K,l,N,t⟩ := many_near w p
    refine ⟨1/K,by positivity,eventually_atTop.mpr ⟨N,fun n b k s f ↦ ?_⟩⟩
    rw [one_div,inv_mul_le_iff₀ l]
    exact t _ b _ _ (fun c hc ↦ f c (u hc))

public theorem rich_center (b : ↑centers) : Rich b.val r ↔ inradius b < r := by
  rw [rich_iff]
  constructor
  · rintro ⟨z,v,u⟩
    have w : z ∉ (componentOf b).val :=
      fun e ↦ (frontier_subset u).2 (connectedComponentIn_subset _ b.val e)
    exact (disk_le b ball_infDist_compl_subset w).trans_lt ((dist_comm _ _).trans_lt (mem_ball.mp v))
  · intro h
    obtain ⟨z,t,e⟩ := nearest b
    exact ⟨z,mem_ball.mpr ((dist_comm _ _).trans_lt (e.symm.trans_lt h)),t⟩

public theorem coverage (p : 0 < r) (h : ∃ᶠ n in atTop, ∃ b : ↑centers, index b = n ∧
    ¬ Rich b.val (r*dist c b.val)) : Ample c := by
  apply ReturnRatio.frequent (show 0 < 1/r^2 by positivity)
  refine h.mono (fun n e ↦ ?_)
  obtain ⟨b,m,u⟩ := e
  have t := le_of_not_gt (mt (rich_center b).mpr u)
  refine ⟨b,m,0,fun x hx ↦ ?_⟩
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm,← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (t.trans ((inradius_le b _).trans (radius_le b hx))) _

public theorem obstruction (p : 0 < r) (e : ¬Ample c) :
    ∀ᶠ n in atTop, ∀ b : ↑centers, index b = n → Rich b.val (r*dist c b.val) := by
  by_contra! g
  exact e (coverage p g)

end
end MandelbrotArea.Periods.CenterCount
