module

public import MandelbrotArea.SurgeryAttachCenter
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
# A nearby satellite costs multiplicity proportional to multiplier depth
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

@[expose] public def Regular (G : ↑components) (z : ℂ) :=
  ∃ a : ℂ, ∃ r : ℝ, RegularArc G a r ∧ 4*(1-‖z‖) ≤ r ∧ dist z a ≤ 2*(1-‖z‖)

public lemma fraction (e : period V = period G*k) (p : 0 < k) :
    times n G < (k:ℝ) * (times n V + 1) := by
  have d : n/period G < k * (n/period G/k + 1) := by
    have h := Nat.mod_lt (n/period G) p
    have v := Nat.mod_add_div (n/period G) k
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [Nat.div_div_eq_div_mul,← e] at d
  unfold times
  exact_mod_cast d

public lemma child_period (e : period V = period G*k) (p : 0 < k)
    (q : 0 < δ) (g : δ*k ≤ 16) (l : 32 ≤ δ*times n G) :
    period V ≤ n ∧ δ*times n G < 32 * times n V := by
  have v := mul_lt_mul_of_pos_left (fraction (n:=n) e p) q
  have w := mul_le_mul_of_nonneg_right g (add_nonneg (times_nonneg n V) zero_le_one)
  have j : 0 < times n V := by linarith only [l,v,w]
  have u : 0 < n/period V := by unfold times at j; exact_mod_cast j
  exact ⟨by simpa using (Nat.le_div_iff_mul_le (period_pos V)).mp u,
    by linarith only [l,v,w]⟩

public theorem child (s : c ∉ attracting) (r : Regular G z) (v : ‖z‖ < 1)
    (l : 32 ≤ (1-‖z‖)*times n G) :
    ∃ V : ↑components, period V ≤ n ∧
      dist c (central V).val ≤ 64 * dist (Dirichlet.g G z) c ∧
      (1-‖z‖)*times n G < 32*times n V ∧
      ∃ (k : ℕ) (w : ℂ) (F : ℂ → ℂ), Contact G V w k F ∧
        8 < (1-‖z‖)*k ∧ (1-‖z‖)*k ≤ 16 ∧ dist w z ≤ 3*(1-‖z‖) := by
  obtain ⟨a,R,u,b,t⟩ := r
  have p := sub_pos.mpr v
  obtain ⟨k,w,h,m,x,y,d⟩ := angle u.unit p (by linarith only [norm_nonneg z])
  obtain ⟨V,F,_,g⟩ := all_satellites G h m
  obtain ⟨e,q⟩ := child_period g.periods (one_pos.trans m) p y l
  exact ⟨V,e,center_bound s u v b t g x d,q,k,w,F,g,x,y,by
    linarith only [d,t,dist_triangle_right w z a]⟩

end Attach

end
end MandelbrotArea.Periods.Surgery
