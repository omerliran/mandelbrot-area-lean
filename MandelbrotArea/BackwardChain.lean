module

public import MandelbrotArea.CycleDisk
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Long regular inverse branches

Repeat the inverse at the repelling point. All intermediate iterates
remain separated from zero by a constant independent of the length.
Reflection sends the preimage to the critical side.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}

variable {s : ℂ}

@[expose] public def link (G H : ℂ × ℂ → ℂ) (v : ℂ × ℂ) := G (v.1,H v)

public lemma Back.linked (h : Back H m d s z) (g : Back G q d s (H (s,z))) :
    Back (link G H) (q+m) d s z := by
  have u := g.value
  unfold point at u
  refine ⟨g.analytic.comp_of_eq (analyticAt_fst.prod h.analytic) rfl,?_,fun i hi ↦ ?_⟩
  · rw [point,Nat.add_comm,iterate_add_apply,link,u]
    exact h.value
  · by_cases t : i < q
    · exact g.gap i t
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt t)
    rw [point,Nat.add_comm,iterate_add_apply,link,u]
    exact h.gap j (by omega)

public lemma Back.smaller (h : Back G m d s z) (l : r ≤ d) :
    Back G m r s z := ⟨h.analytic,h.value,fun i hi ↦ l.trans_lt (h.gap i hi)⟩

public lemma Back.reflect (h : Back G m d s z) (p : 0 < m) :
    Back (-G) m d s z := by
  refine ⟨h.analytic.neg,(reflected p _ _).trans h.value,fun i hi ↦ ?_⟩
  cases i with
  | zero => simpa only [point,iterate_zero_apply,Pi.neg_apply,norm_neg] using h.gap 0 hi
  | succ i => rw [Pi.neg_apply,reflected (Nat.succ_pos i)]; exact h.gap _ hi

@[expose] public def chain (G H : ℂ × ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => H
  | n+1 => link G (chain G H n)

public theorem Disk.chain_bounds (o : Disk b G q A d k s) (pk : 0 < k) (uk : k < 1)
    (p : 0 < A) (t : Back H m r s z) (l : dist (H (s,z)) (b s) ≤ A) (n : ℕ) :
    Back (chain G H n) (q*n+m) (min d r) s z ∧
    dist (chain G H n (s,z)) (b s) ≤ k^n*A := by
  induction n with
  | zero =>
    simpa only [chain,Nat.mul_zero,zero_add,pow_zero,one_mul] using
      And.intro (t.smaller (min_le_right d r)) l
  | succ n ih =>
    have a := ih.2.trans (mul_le_of_le_one_left p.le (pow_le_one₀ pk.le uk.le))
    have f := (o.back _ a).smaller (min_le_left d r)
    rw [chain,show q*(n+1)+m = q+(q*n+m) by ring,pow_succ',mul_assoc]
    exact ⟨ih.1.linked f,(o.contracts _ a).trans (mul_le_mul_of_nonneg_left ih.2 pk.le)⟩

end
end MandelbrotArea.Periods.Renorm.Landing
