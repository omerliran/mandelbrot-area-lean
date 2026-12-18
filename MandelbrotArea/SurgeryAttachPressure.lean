module

public import MandelbrotArea.SurgeryAttachChild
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
# Bounded local influence controls every multiplier mark facing a regular arc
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
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public structure Thin (c : ℂ) (n : ℕ) (d L B : ℝ) : Prop where
  positive : 0 < d
  wide : 4 ≤ L
  base : 1 ≤ B
  local_sum : Crowd.total c n d (Circuit.near c n (64*(L*d))) ≤ B

namespace Thin

variable (u : Thin c n D L B)
include u

public lemma small (s : c ∉ attracting) (p : period V ≤ n)
    (v : dist c (central V).val ≤ 64*(L*D)) :
    times n V ≤ 65*L*B := by
  have h := Circuit.mem_near.mpr ⟨p,v⟩
  have k := (charge_le u.positive.le h).trans u.local_sum
  rw [← mul_assoc] at v
  exact (times_le (n:=n) s u.positive v).trans
    (mul_le_mul (by linarith only [u.wide]) k (charge_nonneg c n u.positive.le V)
      (by linarith only [u.wide]))

public lemma large : 32 ≤ 2*L*(2048*B) := by
  linarith only [one_le_mul_of_one_le_of_one_le
    (le_trans (by norm_num) u.wide) u.base]

public lemma obstruct (s : c ∉ attracting) (h : ‖z‖ < 1)
    (v : dist (Dirichlet.g G z) c ≤ L*D)
    (q : 2*L*(2048*B) < times n G*(1-‖z‖)) :
    ¬Regular G z := by
  intro y
  have w := u.large.trans q.le
  rw [mul_comm (times n G)] at w
  obtain ⟨V,p,k,t,_⟩ := child s y h w
  have d := u.small s p (k.trans (mul_le_mul_of_nonneg_left v (by norm_num)))
  linarith only [d,t,q,u.large]

public theorem geometry (s : c ∉ attracting)
    (r : ∀ G : ↑components, period G ≤ n → 2*(L*D) < dist c (central G).val →
      ∀ z : ℂ, ‖z‖ < 1 → dist (Dirichlet.g G z) c ≤ L*D →
        2*L*(2048*B) < times n G*(1-‖z‖) → Regular G z) :
    Geometry c n D L (2048*B) := by
  refine ⟨u.positive,u.wide,by linarith only [u.base],?_,fun G h i z v k ↦ ?_⟩
  · have y := mul_pos (lt_of_lt_of_le (by norm_num) u.wide) u.positive
    have t : Circuit.near c n (2*(L*D)) ⊆ Circuit.near c n (64*(L*D)) := by
      intro V a
      obtain ⟨p,l⟩ := Circuit.mem_near.mp a
      exact Circuit.mem_near.mpr ⟨p,by linarith only [l,y]⟩
    apply (Finset.sum_le_sum_of_subset_of_nonneg t
      (fun V _ _ ↦ charge_nonneg c n u.positive.le V)).trans
    exact u.local_sum.trans (by linarith only [u.base])
  exact le_of_not_gt (fun q ↦ u.obstruct s v k q (r G h i z v k q))

end Thin

end Attach

end
end MandelbrotArea.Periods.Surgery
