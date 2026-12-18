module

public import MandelbrotArea.SurgeryBarrierLog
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
# The radial projection estimate priced at the actual centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

open Sublevel

open scoped Classical

/-- A center of period $p$ has multiplicity $n/p$ and one incomplete
return of length $n\bmod p$. This factor compensates for the incomplete
return. -/
@[expose] public def allowance (n : ℕ) (B : ℝ) (V : ↑components) :=
  max 1 ((B / ‖dyn (central V).val (n%period V)‖) ^
    (1 / ((n/period V:ℕ):ℝ)))

@[expose] public def cost (n : ℕ) (B : ℝ) (V : ↑components) :=
  ((n/period V:ℕ):ℝ) * Real.sqrt (allowance n B V)

@[expose] public def total (c : ℂ) (n : ℕ) (B : ℝ) :=
  ∑ V ∈ roots c n B, cost n B V

public lemma allowance_large (n : ℕ) (B : ℝ) (V : ↑components) : 1 ≤ allowance n B V :=
  le_max_left _ _

public lemma single (h : V ∈ roots c n B) : ((n/period V:ℕ):ℝ) ≤ total c n B := by
  have y := Real.sqrt_le_sqrt (allowance_large n B V)
  rw [Real.sqrt_one] at y
  exact (le_mul_of_one_le_right (Nat.cast_nonneg _) y).trans
    (Finset.single_le_sum (f:=cost n B) (fun _ _ ↦ by unfold cost;positivity) h)

public lemma incomplete (n : ℕ) (V : ↑components) :
    0 < ‖dyn (central V).val (n%period V)‖ := by
  have k := Nat.mod_lt n (period_pos V)
  exact norm_pos_iff.mpr ((before V (Dirichlet.center_in V)).weaken (by omega :
    n%period V ≤ period V - 1)).nonzero

public lemma root_bound (l : 0 < k) (a : 0 ≤ r) (p : 0 < d)
    (v : r^k*d ≤ B) :
    r ≤ (B / d) ^ (1 / (k:ℝ)) := by
  have t : 0 < (k:ℝ) := by exact_mod_cast l
  have h := Real.rpow_le_rpow (pow_nonneg a k) ((le_div_iff₀ p).mpr v)
    (show 0 ≤ 1/(k:ℝ) by positivity)
  rwa [← Real.rpow_natCast_mul a,mul_one_div,div_self t.ne',Real.rpow_one] at h

public lemma local_cost (h : V ∈ roots c n B) :
    radius (Sublevel.piece c n B) (central V).val * jac V ≤ allowance n B V := by
  obtain ⟨l,j⟩ := mem_roots.mp h
  have p := (norm_nonneg _).trans_lt (Sublevel.piece_lt j)
  have k := Sublevel.region c ((period_pos V).trans_le l) p
  have y := radius_pos k.op k.bounded j
  have t := Terminal.remainder_bound (V:=V) y
    (fun _ m ↦ maximum k (disk_closure k.op k.bounded j (sphere_subset_closedBall m)))
  exact le_max_of_le_right (root_bound (Nat.div_pos l (period_pos V))
    (mul_nonneg y.le (jac_pos V).le) (incomplete n V) t)

end Barrier

end
end MandelbrotArea.Periods.Surgery
