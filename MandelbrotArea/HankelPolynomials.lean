module

public import MandelbrotArea.HankelExtremes
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# State polynomials

At positive time n the rotated partial sum is a monic polynomial of
degree n. At the infinitely many resonant directions these partial sums
converge to zero.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Resolvent
noncomputable section

open scoped ComplexConjugate

variable {D : Distribution} {C : ℝ} {f g : ℕ → ℂ} {n k m : ℕ} {w a : Phase}


open Polynomial
open Metric

@[expose] public def rotation : ℕ → Polynomial ℂ
  | 0 => 0
  | n+1 => X * (rotation n + Polynomial.C (sequence n:ℂ))

public lemma rotation_eval (w : Phase) (n : ℕ) :
    (rotation n).eval w.val = state (fun i ↦ (sequence i:ℂ)) w n := by
  induction n with
  | zero => simp [rotation,state]
  | succ n h => rw [rotation,eval_mul,eval_X,eval_add,eval_C,h,state]

public theorem rotation_decay (w : Phase) {q : ℕ} (p : w.val^q = -1) :
    Tendsto (fun n ↦ (rotation n).eval w.val) atTop (𝓝 0) := by
  have t : (distribution.weight w:ℂ) ≠ 0 := by
    change (atom w:ℂ) ≠ 0
    exact_mod_cast (atom_pos p).ne'
  simpa only [rotation_eval,mul_div_cancel_left₀ _ t,zero_div] using
    (signal.atom_zero w).div_const (distribution.weight w:ℂ)

public lemma rotation_coeff {n j : ℕ} (l : n < j) : (rotation n).coeff j = 0 := by
  induction n generalizing j with
  | zero => simp [rotation]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [rotation,coeff_X_mul,Polynomial.coeff_add,ih (by omega),coeff_C,ite_eq_right (by omega),zero_add]

public lemma rotation_top {n : ℕ} (p : 0 < n) : (rotation n).coeff n = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rotation,coeff_X_mul,Polynomial.coeff_add,coeff_C]
    rcases n.eq_zero_or_pos with rfl|b
    · simp [rotation,initial]
    rw [ite_eq_right b.ne',add_zero,ih b]

public lemma vanishing {P : Polynomial ℂ}
    (h : ∀ w : Phase, ∀ q : ℕ, w.val^q = -1 → P.eval w.val = 0) : P = 0 := by
  by_contra ne
  let U := {z : ℂ | P.IsRoot z} \ {1}
  have a : U.Finite := (finite_setOfPred_isRoot ne).subset sdiff_subset
  have b : Uᶜ ∈ 𝓝 (1:ℂ) := a.isClosed.isOpen_compl.mem_nhds (by simp [U])
  obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp b
  obtain ⟨w,v,g,q,e⟩ := resonant_near (norm_one (α:=ℂ)) p
  have d : w ≠ 1 := fun e' ↦ by norm_num [e'] at e
  exact l v ⟨h ⟨w,g⟩ q e,d⟩

end
end MandelbrotArea.Periods.Resolvent
