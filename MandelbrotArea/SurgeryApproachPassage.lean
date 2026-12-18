module

public import MandelbrotArea.SurgeryApproachCoverage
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
# Low local influence gives either a chart or an actual exterior contact
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Approach

open Visits
open scoped ComplexConjugate Classical
variable {H G : ↑components} {d K η α ρ : ℝ}

open Crowd

public structure Passage (c : ℂ) (n : ℕ) (d L B : ℝ) (G : ↑components) : Prop where
  period_le : period G ≤ n
  older : 2*(L*d) < dist c (central G).val
  hit : ∃ z : ℂ, ‖z‖ < 1 ∧ dist (Dirichlet.g G z) c ≤ L*d ∧
    2*L*B < times n G * (1-‖z‖)

public lemma geometry_or_passage (p : 0 < d) (w : 4 ≤ L) (b : 1 ≤ B)
    (t : Crowd.total c n d (Circuit.near c n (2*(L*d))) ≤ B) :
    Geometry c n d L B ∨ ∃ G : ↑components, Passage c n d L B G := by
  apply or_iff_not_imp_right.mpr
  intro f
  exact ⟨p,w,b,t,fun G h a z v m ↦ le_of_not_gt
    (fun y ↦ f ⟨G,h,a,z,v,m,y⟩)⟩

public theorem alternative (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (h : period H ≤ n) (v : 1 ≤ A)
    (t : Crowd.total c n (dist c (central H).val) (Crowd.window c C n H) ≤ A*times n H) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*A) ∨
      ∃ G : ↑components, Passage c n (dist c (central H).val)
        (Crowd.width C n H) (A*times n H) G := by
  have u := geometry_or_passage (center_dist_pos s H) (width_four C n H)
    (one_le_mul_of_one_le_of_one_le v (times_one h)) t
  exact u.imp_left (Crowd.contact s a l h (width_budget C h v))

namespace Passage

variable (u : Passage c n d L B G)
include u

public lemma large : 2*L*B < times n G := by
  obtain ⟨z,_,_,h⟩ := u.hit
  exact h.trans_le (mul_le_of_le_one_right (times_nonneg _ _)
    (sub_le_self _ (norm_nonneg _)))

public lemma encounter (a : 0 < L) (b : 0 < B)
    (q : 2*d*(times n G)^2 ≤ Real.exp K * (L * B^2 * dist c (central G).val)) :
    Encounter c G K := by
  obtain ⟨z,v,h,k⟩ := u.hit
  have w := u.older
  have y := pow_le_pow_left₀ (by positivity) k.le 2
  rw [mul_pow (times n G)] at y
  have j := times_one u.period_le
  have g := one_pos.trans_le j
  refine ⟨z,v,by linarith only [h,w],?_⟩
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos g)
  have r := mul_le_mul_of_nonneg_right y
    (mul_nonneg (Real.exp_pos K).le (dist_nonneg (x:=c) (y:=(central G).val)))
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (times n G)),
    mul_le_mul_of_nonneg_right q a.le,r]

end Passage

end Approach

end
end MandelbrotArea.Periods.Surgery
