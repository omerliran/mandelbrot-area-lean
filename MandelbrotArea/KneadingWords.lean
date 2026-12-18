module

public import MandelbrotArea.KneadingReal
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
# The sign at the last return in an extremal real renormalization

The derivative product mirrors the signs before the next multiple of
the period. Its sign reverses after the first multiple and stays
reversed through the last one. The orientation theorem at the next
level then fixes the previously unspecified sign.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Kneading
noncomputable section


open RealBounds
variable {a c x y z : ℝ} {q i j n k m : ℕ}

variable {b : ℕ → ℕ}

@[expose] public def FullRun (x : ℝ) (q m : ℕ) :=
  ∀ k : ℕ, 2 ≤ k → k ≤ m+2 → Q x (q*k) * Q x q < 0

public lemma d_live (r : Row x q) (p : 0 < i) : d x i ≠ 0 := by
  induction i,p using Nat.le_induction with
  | base => rw [d_one]; exact one_ne_zero
  | succ i p ih => rw [d_next _ p]; exact mul_ne_zero (mul_ne_zero two_ne_zero (r.nonzero _ p)) ih

public lemma next_product (r : Row x q) (k : ℕ) :
    0 < d x (q*(k+1)) * d x (1+q*k) * d x q := by
  rw [Nat.mul_succ,add_comm (q*k)]
  exact compare_d r.pos (fun _ p l ↦ row_shift r p l _) (d_live r (by omega))

public lemma reversed (r : Row x q) (s : Run x q m) (a : 2 ≤ k) (l : k ≤ m+2) :
    d x (q*k) * d x q < 0 := by
  have p := r.pos
  induction k,a using Nat.le_induction with
  | base =>
    have t := next_product r 1
    rw [mul_one,add_comm 1 q,d_next x p,mul_right_comm] at t
    have v : 2*Q x q*d x q < 0 := by linarith [r.orientation]
    exact neg_of_mul_pos_left t v.le
  | succ k e ih =>
    have h := ih (by omega)
    have t := next_product r k
    rw [add_comm 1,d_next x (Nat.mul_pos p (by omega)),mul_right_comm] at t
    have u : 0 < Q x (q*k) * d x q := by
      have y := mul_pos_of_neg_of_neg (s k e l) r.orientation
      rw [show Q x (q*k)*Q x q*(Q x q*d x q)=Q x (q*k)*d x q*Q x q^2 by ring] at y
      exact pos_of_mul_pos_left y (sq_nonneg _)
    have v : 2*Q x (q*k)*d x (q*k) < 0 := by
      linarith [pos_negative u (show d x q*d x (q*k) < 0 by rwa [mul_comm])]
    exact neg_of_mul_pos_left t v.le

public theorem last (r : Row x q) (s : Run x q m) (t : Row x (q*(m+2))) :
    FullRun x q m := by
  intro k a l
  rcases l.lt_or_eq with y|rfl
  · exact s _ a y
  have v := reversed r s a le_rfl
  have u := mul_pos_of_neg_of_neg t.orientation v
  rw [show Q x (q*(m+2))*d x (q*(m+2))*(d x (q*(m+2))*d x q)=
    Q x (q*(m+2))*d x q*d x (q*(m+2))^2 by ring] at u
  exact pos_negative (pos_of_mul_pos_left u (sq_nonneg _)) (by rw [mul_comm]; exact r.orientation)

/-- All tests below are strict comparisons of signs in one real orbit. -/
public structure Word (b : ℕ → ℕ) (x : ℝ) : Prop where
  long : ∀ i, 64 ≤ b i
  starts : Q x 1 < 0
  tail : ∀ i, FullRun x (periods b i) (b i)
  copy : ∀ i j, 0 < j → j < periods b i → ∀ k : ℕ,
    0 < Q x (j + periods b i*k) * Q x j

/-- At geometric levels only the non-final multiples need to be tested. -/
public structure Levels (b : ℕ → ℕ) (x : ℝ) : Prop where
  long : ∀ i, 64 ≤ b i
  level : ∀ i, HasLevel (x:ℂ) (periods b (i+1))
  signs : ∀ i, Run x (periods b i) (b i)

public lemma increasing (b : ℕ → ℕ) : StrictMono (periods b) := by
  have p (i : ℕ) : 0 < periods b i := by
    induction i with
    | zero => simp [periods]
    | succ i ih => rw [periods]; positivity
  exact strictMono_nat_of_lt_succ fun i ↦ by
    rw [periods]; exact lt_mul_of_one_lt_right (p _) (by omega)

public theorem Levels.row (s : Levels b x) (j : ℕ) : Row x (periods b j) := by
  refine ⟨frequently_atTop.mpr fun n ↦ ⟨periods b (n+1),?_,s.level n⟩,?_⟩
  · exact (Nat.le_succ n).trans ((increasing b).id_le (n+1))
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact Or.inr (s.level _)

public theorem Levels.word (s : Levels b x) : Word b x :=
  ⟨s.long,by simpa only [periods,d_one,mul_one] using (s.row 0).orientation,
    fun i ↦ last (s.row i) (s.signs _) (s.row (i+1)),
    fun i _ p l ↦ row_shift (s.row i) p l⟩

public theorem levels (s : Pattern b (x:ℂ)) : Levels b x := by
  refine ⟨s.long,fun i ↦ ?_,fun i ↦ block_run (row s i) (s.test i)⟩
  have p : 1 < periods b (i+1) := (increasing b) (Nat.succ_pos i)
  exact (row s (i+1)).level.resolve_left p.ne'

end
end MandelbrotArea.Periods.Renorm.Kneading
