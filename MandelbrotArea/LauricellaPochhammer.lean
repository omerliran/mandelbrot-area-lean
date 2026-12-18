module

public import MandelbrotArea.LauricellaConstants
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Identification of both Pochhammer rows in the Srivastava–Daoust series
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

/-- The positive integer Pochhammer symbol. -/
@[expose] public def rising (u n : ℕ) := (u.ascFactorial n:ℝ)

public lemma rising_pos (n h : ℕ) : 0 < rising (h+1) n := by
  have p := Nat.factorial_mul_ascFactorial h n
  have e : 0 < h.factorial * (h+1).ascFactorial n := p.symm ▸ Nat.factorial_pos _
  unfold rising
  exact_mod_cast (Nat.pos_of_mul_pos_left e)

public lemma ratio (h n : ℕ) :
    ((h:ℝ)+n+1) * rising (h+1) n = (h+1) * rising (h+2) n := by
  have p := Nat.factorial_mul_ascFactorial h n
  have q := Nat.factorial_mul_ascFactorial (h+1) n
  rw [Nat.factorial_succ,show h+1+n=h+n+1 by omega,Nat.factorial_succ] at q
  have r : (h+n+1) * (h+1).ascFactorial n = (h+1) * (h+2).ascFactorial n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos h)
    rw [mul_left_comm, p,← q]
    ring
  unfold rising
  exact_mod_cast r

/-- Srivastava–Daoust coefficients with top parameters 1, h+1 and
bottom parameters 2, h+2. The rows are 1+b, a and b, a respectively. -/
@[expose] public def sdTerm (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) :=
  ((rising 1 (total b d) * rising (h+1) (dot a d) /
    (rising 2 (dot b d) * rising (h+2) (dot a d) * denom d) : ℝ) : ℂ) * mon c d

@[expose] public def sdValue (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) :=
  ∑' d, sdTerm h a b c d

public lemma sdTerm_eq (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) (d : ι → ℕ) :
    sdTerm h a b c d = (h+1:ℂ) * (term 1 b c d / ((h+dot a d:ℂ)+1)) := by
  have e : rising 1 (total b d) = (total b d).factorial := by
    unfold rising
    exact_mod_cast (show Nat.ascFactorial 1 (total b d) = _ from
      by simp)
  have u : rising 2 (dot b d) = (dot b d+1).factorial := by
    unfold rising
    exact_mod_cast (show Nat.ascFactorial 2 (dot b d) = _ from
      by simpa [add_comm] using Nat.factorial_mul_ascFactorial 1 (dot b d))
  have q : rising (h+1) (dot a d) = ((h:ℝ)+1) * rising (h+2) (dot a d) / (h+dot a d+1) :=
    (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (ratio h _))
  have r := rising_pos (dot a d) (h+1)
  have l : rising (h+2) (dot a d) ≠ 0 := r.ne'
  rw [sdTerm,e,u,q,term,coeff_one]
  push_cast
  have g : (rising (h+2) (dot a d):ℂ) ≠ 0 := by exact_mod_cast l
  field_simp

public theorem Small.sd_absolute (p : Small b c) (h : ℕ) (a : ι → ℕ) :
    Summable fun d ↦ ‖sdTerm h a b c d‖ := by
  simp only [sdTerm_eq,norm_mul]
  exact (p.integral_absolute h a).mul_left _

public theorem integral_eq (h : ℕ) (a b : ι → ℕ) (c : ι → ℂ) :
    integralSeries h a b c = (h+1:ℂ)⁻¹ * sdValue h a b c := by
  have p : (h+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero h
  simp only [sdValue,sdTerm_eq,tsum_mul_left,inv_mul_cancel_left₀ p,integralSeries]

end
end MandelbrotArea.Lauricella
