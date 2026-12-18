module

public import MandelbrotArea.SurgeryMarginBarrier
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
# Linear control of small multiplier marks by a second point on the center disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Margin

open Visits
open scoped Classical
open Crowd

variable {H G : ↑components} {D d α β T u h₀ : ℝ}


public lemma radial_jac (G : ↑components) (v : ‖y‖ < 1) :
    (1-‖y‖)^2 * dist (Dirichlet.g G y) (central G).val * jac G ≤ ‖y‖ := by
  have u := Univalent.growth (Approach.univalent G).ana (Approach.univalent G).inj v
  rw [show Dirichlet.g G 0 = (central G).val from (inverseBranch _).center,
    ← dist_eq_norm,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr v)),mul_comm] at u
  have m : jac G * ‖deriv (Dirichlet.g G) 0‖ = 1 := by
    have a := congrArg norm (inverseBranch (central G)).derivative
    rw [norm_mul,norm_one] at a
    rw [show jac G = ‖centerDerivative (central G).val (Periods.index (central G))‖ from by
      rw [Periods.index,central_spec]; rfl]
    exact a
  apply (mul_le_mul_of_nonneg_right u (jac_pos G).le).trans
  rw [mul_comm _ (jac G),← mul_assoc,m,one_mul]


public lemma increment (H : ↑components) (v : ‖z‖ ≤ 1/2) :
    dist (Dirichlet.g H z) (central H).val ≤ 16*‖z‖ * Edge.radius H := by
  have y := radial_jac H (by linarith only [v] : ‖z‖ < 1)
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (show (1:ℝ)/2 ≤ 1-‖z‖ by linarith only [v]) 2
  have j := jac_pos H
  apply le_of_mul_le_mul_right _ j
  linarith only [y,mul_le_mul_of_nonneg_right q
    (mul_nonneg (dist_nonneg (x:=Dirichlet.g H z) (y:=(central H).val)) j.le),
    mul_le_mul_of_nonneg_left (Edge.scales H).1 (norm_nonneg z)]

public lemma second_point (s : c ∉ attracting) (H : ↑components) :
    ∃ y ∈ H.val, dist c y = dist c (central H).val - Edge.radius H/2 ∧
      1 ≤ 3*Tangent.depth H y := by
  obtain ⟨z,h,e⟩ := Cone.direction s H
  have p := Edge.pos H
  let y := Cone.along H z (Edge.radius H/2)
  have q : dist y (central H).val = Edge.radius H/2 := by
    simpa only [Cone.start,sub_zero] using Cone.distance H h (half_pos p).le
  have k : Edge.radius H/2 ≤ dist c (central H).val := by
    rw [dist_comm]
    linarith only [p,Edge.off s H]
  have u : ball (central H).val (Edge.radius H) ⊆ H.val := by
    rw [Edge.radius,ReturnRatio.exact_disk,central_spec]
    exact ball_infDist_compl_subset
  refine ⟨y,u (mem_ball.mpr (by linarith only [q,p])),?_,?_⟩
  · simpa only [e] using Cone.distance H h k
  rw [← Tangent.center H]
  exact (Tangent.half u p (by linarith only [q] : 2*dist y (central H).val ≤ Edge.radius H)).1

public lemma weighted_radius (s : c ∉ attracting) (h : Schottky.clear c d n)
    (l : dist c (Dirichlet.g H z) < d) (v : ‖z‖ ≤ 1/64) :
    times n H * Edge.radius H ≤ 12*10^21*d := by
  have p := Edge.pos H
  have a := increment H (by linarith only [v] : ‖z‖ ≤ 1/2)
  obtain ⟨y,b,q,e⟩ := second_point s H
  have j : Edge.radius H/4 ≤ d-dist c y := by
    linarith only [a,l,q,mul_le_mul_of_nonneg_right v p.le,
      dist_triangle c (Dirichlet.g H z) (central H).val]
  have u := depth s h (by linarith only [p,j] : dist c y < d) b
  have i := mul_le_mul j e zero_le_one (by linarith only [p,j])
  linarith only [u,mul_le_mul_of_nonneg_left i (times_nonneg n H)]

end Margin

end
end MandelbrotArea.Periods.Surgery
