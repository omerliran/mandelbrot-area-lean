module

public import MandelbrotArea.SurgeryAttachAngle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Quantitative placement of a satellite center near a specified multiplier mark
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Attach

open Visits Crowd Approach NeutralCycle
open scoped Classical
variable {G H : ↑components} {D δ u T Q : ℝ} {F : ℂ → ℂ}

public lemma speed_depth (s : c ∉ attracting) (u : RegularArc G a r)
    (v : ‖z‖ < 1) (m : z ∈ ball a r) :
    (1-‖z‖)*speed G a ≤ 8 * dist (Dirichlet.g G z) c := by
  have t := u.disk (sub_pos.mpr v) (by linarith only) m
  have q : c ∉ G.val := fun h ↦ s (by rw [← components_cover]; exact mem_iUnion.mpr ⟨G,h⟩)
  have h : c ∉ ball (Arc.extended G z) ((1-‖z‖)*speed G a / 8) := fun w ↦ q (t w)
  rw [mem_ball,Arc.restrict G (mem_ball_zero_iff.mpr v),dist_comm] at h
  linarith only [h]

public lemma center_root (u : RegularArc G a r) (h : Contact G V w k F)
    (q : dist w a ≤ r/4) (y : δ ≤ r) (g : 64 < δ*(k:ℝ)^2) :
    dist (central V).val (Arc.extended G w) ≤ δ * speed G a := by
  have j : 3*(1:ℝ) < r/2 * (k:ℝ)^2 :=
    by linarith only [g,mul_le_mul_of_nonneg_right y (sq_nonneg (k:ℝ))]
  have t := h.radial_speed u q one_pos le_rfl j
  rw [inward,sub_self,Complex.ofReal_zero,show Dirichlet.g V 0 = (central V).val
    from (inverseBranch _).center,rootPoint,← h.root] at t
  have e : speed V 1 * (k:ℝ)^2 = speed G w := h.speed
  have d := u.upper w (mem_ball.mpr (by linarith only [q,u.pos]))
  have b : 0 < (k:ℝ) := by exact_mod_cast (one_pos.trans h.many)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos b)
  linarith only [mul_le_mul_of_nonneg_right t (sq_nonneg (k:ℝ)),e,d,
    mul_lt_mul_of_pos_right g u.regular,u.regular]

public lemma center_bound (s : c ∉ attracting) (u : RegularArc G a r)
    (v : ‖z‖ < 1) (q : 4*(1-‖z‖) ≤ r) (l : dist z a ≤ 2*(1-‖z‖))
    (h : Contact G V w k F) (g : 8 < (1-‖z‖)*k) (e : dist w a ≤ 1-‖z‖) :
    dist c (central V).val ≤ 64 * dist (Dirichlet.g G z) c := by
  have p := sub_pos.mpr v
  have y := angle_size (by linarith only [norm_nonneg z]) g
  have b := center_root u h (by linarith only [q,e]) (by linarith only [q,p]) y
  have m : z ∈ ball a r := mem_ball.mpr (by linarith only [q,l,p])
  have d := u.move (z:=w) (mem_ball.mpr (by linarith only [q,e,p])) m
  rw [Arc.restrict G (mem_ball_zero_iff.mpr v)] at d
  have j := (dist_triangle_right w z a).trans (add_le_add e l)
  have x := mul_le_mul_of_nonneg_left j (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) u.regular.le)
  have t := speed_depth s u v m
  rw [dist_comm]
  linarith only [b,d,x,t,dist_nonneg (x:=Dirichlet.g G z) (y:=c),
    dist_triangle (central V).val (Arc.extended G w) (Dirichlet.g G z),
    dist_triangle (central V).val (Dirichlet.g G z) c]

end Attach

end
end MandelbrotArea.Periods.Surgery
