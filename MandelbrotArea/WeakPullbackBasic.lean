module

public import MandelbrotArea.LittleBoundaryCycle
public import MandelbrotArea.PrincipalSurgeryEscape
public import MandelbrotArea.CubicRepelPowers
public import MandelbrotArea.RadialSumAccessLanding
public import MandelbrotArea.StationaryRegularity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quantitative transfer through one fixed dynamical chart
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Rim
noncomputable section
open Motion Outside Renorm Renorm.Julia Renorm.Access Gluing
open Ramified.Landing.FullPull.Gap.RigidReturn.Sweep

variable {f g : ℂ → ℂ} {x y z c w : ℂ} {h : ℂ ≃ₜ ℂ}
  {U V : Set ℂ} {m n N : ℕ} {C η ε : ℝ}

/-- A single distortion constant for a homeomorphism bounds the
derivative of every locally conjugate germ whose counterpart has
derivative norm below two. Differentiability of the conjugacy is not used. -/
public theorem pull_slope
    (a : ∀ x y z, dist x y ≤ 2 * dist x z →
      dist (h.symm x) (h.symm y) ≤ C * dist (h.symm x) (h.symm z))
    (b : h ∘ f =ᶠ[𝓝 x] g ∘ h)
    (c₀ : HasDerivAt f y x) (d : HasDerivAt g z (h x)) (s : ‖z‖ < 2) (fx : f x = x) :
    ‖y‖ ≤ C := by
  have gx : g (h x) = h x := (show g (h x) = h (f x) from b.self_of_nhds.symm).trans
    (congrArg h fx)
  have j : ∀ᶠ v in 𝓝 (h x), dist (h x) (g v) ≤ 2 * dist (h x) v := by
    have e := d.tendsto_slope.norm.eventually (gt_mem_nhds s)
    filter_upwards [eventually_nhdsWithin_iff.mp e] with v m
    by_cases q : v = h x
    · subst v
      simp [gx]
    specialize m q
    rw [slope_def_field,norm_div,div_lt_iff₀ (norm_sub_pos_iff.mpr q),gx] at m
    rw [dist_comm,dist_comm (h x) v,dist_eq_norm,dist_eq_norm]
    exact m.le
  apply le_of_tendsto c₀.tendsto_slope.norm
  filter_upwards [self_mem_nhdsWithin, ((h.continuous.tendsto x).eventually j).filter_mono
    nhdsWithin_le_nhds,b.filter_mono nhdsWithin_le_nhds] with v m l e
  have i : v ≠ x := m
  have k := a (h x) (g (h v)) (h v) l
  change h (f v) = g (h v) at e
  rw [← e,h.symm_apply_apply,h.symm_apply_apply,h.symm_apply_apply] at k
  rw [slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr i),fx]
  rw [dist_comm,dist_comm x v,dist_eq_norm,dist_eq_norm] at k
  exact k

end
end MandelbrotArea.Periods.Parapuzzle.Rim
