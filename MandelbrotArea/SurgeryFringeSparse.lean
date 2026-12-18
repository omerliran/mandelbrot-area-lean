module

public import MandelbrotArea.SurgeryFringeWidth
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
# The local center sum bounds access through any adequate analytic collar
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Fringe

open Visits Crowd Approach NeutralCycle
open scoped Classical ComplexConjugate
variable {G H : ↑components} {D δ T Q : ℝ} {F : ℂ → ℂ}

public structure Sparse (c : ℂ) (n : ℕ) (D L B : ℝ) : Prop where
  positive : 0 < D
  wide : 4 ≤ L
  base : 1 ≤ B
  local_sum : Crowd.total c n D (Circuit.near c n (331776*(L*D))) ≤ B

namespace Sparse

variable (u : Sparse c n D L B)
include u

public lemma restrict (m : T ≤ 331776) :
    Crowd.total c n D (Circuit.near c n (T*(L*D))) ≤ B := by
  have p := mul_pos (lt_of_lt_of_le (by norm_num) u.wide) u.positive
  have t : Circuit.near c n (T*(L*D)) ⊆ Circuit.near c n (331776*(L*D)) := by
    intro V a
    obtain ⟨y,l⟩ := Circuit.mem_near.mp a
    exact Circuit.mem_near.mpr ⟨y,l.trans (mul_le_mul_of_nonneg_right m p.le)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg t
    (fun V _ _ ↦ charge_nonneg c n u.positive.le V)).trans u.local_sum

public lemma thin : Attach.Thin c n D L B :=
  ⟨u.positive,u.wide,u.base,u.restrict (by norm_num)⟩

public lemma small (s : c ∉ attracting) (p : period V ≤ n)
    (v : dist c (central V).val ≤ 331776*(L*D)) :
    times n V ≤ 331777*L*B := by
  have h := Circuit.mem_near.mpr ⟨p,v⟩
  have k := (charge_le u.positive.le h).trans u.local_sum
  rw [← mul_assoc] at v
  exact (times_le (n:=n) s u.positive v).trans
    (mul_le_mul (by linarith only [u.wide]) k (charge_nonneg c n u.positive.le V)
      (by linarith only [u.wide]))

public lemma cost : 2*L*(2048*B) ≤ 2*L*(10^7*B) := by
  linarith only [u.thin.large]

/-- Every point with sufficiently large depth relative to the
derivative record must have both kinds of degeneracy. -/
public theorem narrow (s : c ∉ attracting) (b : ‖c‖ ≤ 2) (v : ‖z‖ < 1)
    (p : dist (Dirichlet.g G z) c ≤ L*D)
    (t : 2*L*(10^7*B) < times n G*(1-‖z‖)) :
    ¬Attach.Regular G z ∧
      ∀ r : ℝ, Collar G r → r < 8*(1-‖z‖)*(1+|Real.log (L*D)|) := by
  refine ⟨u.thin.obstruct s v p (u.cost.trans_lt t),fun r h ↦ ?_⟩
  by_contra! j
  have k := u.thin.large.trans (u.cost.trans t.le)
  rw [mul_comm (times n G)] at k
  have w := mul_pos (lt_of_lt_of_le (by norm_num) u.wide) u.positive
  obtain ⟨V,a,d,e,_⟩ := satellite s b h v p w j k
  linarith only [t,e,u.small s a d,u.thin.large]

end Sparse

end Fringe

end
end MandelbrotArea.Periods.Surgery
