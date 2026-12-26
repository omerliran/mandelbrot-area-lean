module

public import MandelbrotArea.WeakPullbackPower

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pointwise coverage from one straightened quadratic
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Rim
noncomputable section
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

variable {f g : ℂ → ℂ} {x y z c w : ℂ} {h : ℂ ≃ₜ ℂ}
  {U V : Set ℂ} {m n N : ℕ} {C η ε : ℝ}

/-- Arbitrarily small upper bounds on the multiplier excess in a
single straightened map suffice for coverage in the original plane.
There is no hypothesis about the parameter dependence of the chart. -/
public theorem Chart.ample_of_small
    (a : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (p₀ : 0 < n) (s : InfiniteReturns c) (v : w ∈ M)
    (b : ∀ ε : ℝ, 0 < ε → ∃ z m, 0 < m ∧ (quad w)^[m] z = z ∧ ‖mulAt w z m‖ < 1+ε) :
    Ample c := by
  apply Stationary.ample_of_weak
  intro η b₀
  obtain ⟨ε,i,r⟩ := a.pull_threshold p₀ s v b₀
  obtain ⟨z,m,p,q,l⟩ := b ε i
  exact ⟨_,_,r p q l⟩

/-- The contrapositive gives a multiplier gap for every cycle of the
chosen straightened quadratic if coverage fails. -/
public theorem Chart.uniform_gap
    (a : Chart ((quad c)^[n]) (filled ((quad c)^[n]) U) w h)
    (p₀ : 0 < n) (s : InfiniteReturns c) (v : w ∈ M) (b : ¬ Ample c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z m, 0 < m → (quad w)^[m] z = z → 1+ε ≤ ‖mulAt w z m‖ := by
  by_contra! t
  exact b (a.ample_of_small p₀ s v t)

public theorem Straight.ample_of_weak (a : Straight n U V c w) (p₀ : 0 < n)
    (s : InfiniteReturns c)
    (b : ∀ ε : ℝ, 0 < ε → ∃ z m, NearlyNeutral.Cycle w z m ε) : Ample c := by
  obtain ⟨h,k⟩ := a.chart
  apply k.ample_of_small p₀ s a.target
  intro ε i
  obtain ⟨z,m,l⟩ := b ε i
  exact ⟨z,m,l.pos,l.returns,l.close⟩

/-- It is enough to have a sequence of cycles with multiplier norms
converging to one on a principal straightening of a connected return. -/
public theorem ample_of_principal_limit
    (a : Principal ((quad c)^[n]) U w h) (p₀ : 0 < n)
    (i : (0:ℂ) ∈ filled ((quad c)^[n]) U) (s : InfiniteReturns c)
    {z : ℕ → ℂ} {m : ℕ → ℕ}
    (r : ∀ j, 0 < m j ∧ (quad w)^[m j] (z j) = z j)
    (b : Tendsto (fun j => ‖mulAt w (z j) (m j)‖) atTop (𝓝 1)) :
    Ample c := by
  have v := a.critical.mpr i
  apply (a.chart v).ample_of_small p₀ s v
  intro ε l
  obtain ⟨j,f⟩ := (b.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith only [l]))).exists
  exact ⟨z j,m j,(r j).1,(r j).2,f⟩

end
end MandelbrotArea.Periods.Parapuzzle.Rim
