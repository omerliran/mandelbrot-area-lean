module

public import MandelbrotArea.SurgeryConeStop
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# A backwards chain of overlapping parameter disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cone

open Edge Tangent Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


@[expose] public def reserve (H : ↑components) (z : ℂ) (s : ℝ) :=
  48 * (max (Edge.radius H/4) s)^2 * Tangent.depth H (along H z s)

namespace Stop

variable (u : Stop H z t)
include u

public lemma size : Edge.radius H ≤ 2*t := by
  have l : insideRadius H z 0 ≤ insideRadius H z t + dist (along H z 0) (along H z t) :=
    infDist_le_infDist_add_dist
  rw [initial,u.tangent,dist_comm,distance H u.unit u.pos.le] at l
  linarith only [l,u.pos]

public lemma near (p : 0 ≤ s) (a : s ≤ Edge.radius H/2) :
    (Edge.radius H)^2 ≤ reserve H z s := by
  have h : ball (central H).val (Edge.radius H) ⊆ H.val := by
    rw [Edge.radius,exact_disk,central_spec]
    exact ball_infDist_compl_subset
  have l : 2*dist (along H z s) (central H).val ≤ Edge.radius H := by
    rw [← start H z,distance H u.unit p]
    linarith only [a]
  have w := (Tangent.half h (Edge.pos H) l).1
  rw [Tangent.center] at w
  have r := Edge.pos H
  have j := pow_le_pow_left₀ (by positivity : 0 ≤ Edge.radius H/4)
    (le_max_left _ s) 2
  rw [reserve]
  linarith only [j,mul_le_mul_of_nonneg_left w (sq_nonneg (max (Edge.radius H/4) s))]

public lemma step (r : Edge.radius H/2 < s) (q : s ≤ t) :
    reserve H z (9*s/16) ≤ reserve H z s := by
  have a := Edge.pos H
  have p : 0 < s := by linarith only [a,r]
  have h : ball (along H z s) (7*s/8) ⊆ H.val :=
    (ball_subset_ball (u.wide s ⟨p.le,q⟩)).trans ball_infDist_compl_subset
  have l : 2*dist (along H z (9*s/16)) (along H z s) ≤ 7*s/8 := by
    rw [dist_comm,distance H u.unit (by linarith only [p] : 9*s/16 ≤ s)]
    linarith
  have w := (Tangent.half h (by positivity) l).2
  have b := depth_pos (h (mem_ball_self (by positivity)))
  rw [reserve,reserve,max_eq_right (by linarith only [a,r] : Edge.radius H/4 ≤ 9*s/16),
    max_eq_right (by linarith only [a,r] : Edge.radius H/4 ≤ s)]
  linarith only [mul_le_mul_of_nonneg_left w (sq_nonneg s),mul_nonneg (sq_nonneg s) b.le]

end Stop

end Cone

end
end MandelbrotArea.Periods.Surgery
