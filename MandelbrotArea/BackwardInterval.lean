module

public import MandelbrotArea.BackwardContact
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Interval estimates for a real quadratic orbit
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section
variable {x y b c t u v r s a l h : ℝ} {n i j q : ℕ} {z w : ℂ}

public lemma sq_neg (u : t ∈ Icc a b) (v : x ∈ Icc l h)
    (w : h ≤ 0) (m : r ≤ h^2+a) (k : l^2+b ≤ s) : x^2+t ∈ Icc r s := by
  constructor
  · nlinarith only [m,u.1,mul_nonneg (sub_nonneg.mpr v.2)
      (neg_nonneg.mpr (add_nonpos (v.2.trans w) w))]
  · nlinarith only [k,u.2,mul_nonneg (sub_nonneg.mpr v.1)
      (neg_nonneg.mpr (add_nonpos (v.1.trans (v.2.trans w)) (v.2.trans w)))]

public lemma sq_pos (u : t ∈ Icc a b) (v : x ∈ Icc l h)
    (w : 0 ≤ l) (m : r ≤ l^2+a) (k : h^2+b ≤ s) : x^2+t ∈ Icc r s := by
  constructor
  · nlinarith only [m,u.1,mul_nonneg (sub_nonneg.mpr v.1)
      (add_nonneg (w.trans v.1) w)]
  · nlinarith only [k,u.2,mul_nonneg (sub_nonneg.mpr v.2)
      (add_nonneg (w.trans v.1) ((w.trans v.1).trans v.2))]

public lemma mul_interval (u : x ∈ Icc a b) (v : y ∈ Icc l h) (m : 0 ≤ a) (k : 0 ≤ l) :
    x*y ∈ Icc (a*l) (b*h) :=
  ⟨mul_le_mul u.1 v.1 k (m.trans u.1),mul_le_mul u.2 v.2 (k.trans v.1)
    ((m.trans u.1).trans u.2)⟩

public lemma neg_pair (p : x ∈ Icc l h) (q : y ∈ Icc l h) :
    -(x+y) ∈ Icc (-2*h) (-2*l) := by
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

public lemma pos_pair (p : x ∈ Icc l h) (q : y ∈ Icc l h) :
    x+y ∈ Icc (2*l) (2*h) := by
  constructor <;> linarith only [p.1,p.2,q.1,q.2]

@[expose] public def secant (t x y : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => secant t x y n * (run t x n + run t y n)

public lemma difference (t x y : ℝ) (n : ℕ) :
    run t x n - run t y n = (x-y)*secant t x y n := by
  induction n with
  | zero => simp [run,secant]
  | succ n ih =>
    rw [secant,← mul_assoc,← ih,run,run]
    ring

@[expose] public def factor (t x y : ℝ) : ℝ :=
  -(run t x 1+run t y 1) * (run t x 2+run t y 2) *
    -(run t x 3+run t y 3) * -(run t x 4+run t y 4)

public lemma difference_five (t x y : ℝ) :
    run t x 5-x - (run t y 5-y) =
        -factor t x y*(x-y)^2 + (-2*y*factor t x y - 1)*(x-y) := by
  rw [show run t x 5-x - (run t y 5-y) = run t x 5-run t y 5-(x-y) by ring,
    difference]
  simp only [factor,secant,show run t x 0 = x from rfl,show run t y 0 = y from rfl]
  ring

end
end MandelbrotArea.Periods.Backward
