module

public import MandelbrotArea.EnvelopeLog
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite elementary expressions

The generators allow no arbitrary real constants, integer tests,
infinite series or limits. The square root and logarithm use the
principal complex branches.
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public inductive Formula : (ℂ → ℂ) → Prop
  | id : Formula (fun z ↦ z)
  | num (n : ℤ) : Formula (fun _ ↦ (n:ℂ))
  | pi : Formula (fun _ ↦ (π:ℂ))
  | i : Formula (fun _ ↦ I)
  | add {f g : ℂ → ℂ} : Formula f → Formula g → Formula (fun z ↦ f z + g z)
  | sub {f g : ℂ → ℂ} : Formula f → Formula g → Formula (fun z ↦ f z - g z)
  | mul {f g : ℂ → ℂ} : Formula f → Formula g → Formula (fun z ↦ f z * g z)
  | div {f g : ℂ → ℂ} : Formula f → Formula g → Formula (fun z ↦ f z / g z)
  | exp {f : ℂ → ℂ} : Formula f → Formula (fun z ↦ Complex.exp (f z))
  | log {f : ℂ → ℂ} : Formula f → Formula (fun z ↦ Complex.log (f z))
  | sqrt {f : ℂ → ℂ} : Formula f → Formula (fun z ↦ f z ^ ((1/2:ℝ):ℂ))

namespace Formula
public lemma one : Formula (fun _ ↦ (1:ℂ)) := by simpa using num 1
public lemma two : Formula (fun _ ↦ (2:ℂ)) := by simpa using num 2

public lemma neg (v : Formula f) : Formula (fun z ↦ -f z) := by
  simpa using (num (-1)).mul v

public lemma pow (v : Formula f) (n : ℕ) : Formula (fun z ↦ f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simp only [pow_succ]; exact ih.mul v

public lemma sin (v : Formula f) : Formula (fun z ↦ Complex.sin (f z)) :=
  (((v.neg.mul i).exp.sub (v.mul i).exp).mul i).div two

public lemma cos (v : Formula f) : Formula (fun z ↦ Complex.cos (f z)) :=
  ((v.mul i).exp.add (v.neg.mul i).exp).div two

public lemma comp (v : Formula f) (u : Formula g) : Formula (fun z ↦ f (g z)) := by
  induction v with
  | id => exact u
  | num n => exact num n
  | pi => exact pi
  | i => exact i
  | add _ _ a b => exact a.add b
  | sub _ _ a b => exact a.sub b
  | mul _ _ a b => exact a.mul b
  | div _ _ a b => exact a.div b
  | exp _ v => exact v.exp
  | log _ v => exact v.log
  | sqrt _ v => exact v.sqrt

end Formula

@[expose] public def Number (x : ℝ) := Formula (fun _ ↦ (x:ℂ))

namespace Number

public lemma int (z : ℤ) : Number z := by unfold Number; push_cast; exact Formula.num z
public lemma nat (n : ℕ) : Number n := by simpa using int n
public lemma zero : Number 0 := by simpa using int 0
public lemma one : Number 1 := by simpa using int 1
public lemma two : Number 2 := by simpa using int 2
public lemma three : Number 3 := by simpa using int 3
public lemma four : Number 4 := by simpa using int 4
public lemma pi : Number π := Formula.pi

public lemma neg (p : Number x) : Number (-x) := by
  unfold Number at *
  simp only [Complex.ofReal_neg]
  exact p.neg

public lemma add (p : Number x) (q : Number a) : Number (x+a) := by
  unfold Number at *
  simp only [Complex.ofReal_add]
  exact p.add q

public lemma sub (p : Number x) (q : Number a) : Number (x-a) := by
  unfold Number at *
  simp only [Complex.ofReal_sub]
  exact p.sub q

public lemma mul (p : Number x) (q : Number a) : Number (x*a) := by
  unfold Number at *
  simp only [Complex.ofReal_mul]
  exact p.mul q

public lemma div (p : Number x) (q : Number a) : Number (x/a) := by
  unfold Number at *
  simp only [Complex.ofReal_div]
  exact p.div q

public lemma exp (p : Number x) : Number (Real.exp x) := by
  unfold Number at *
  simp only [Complex.ofReal_exp]
  exact p.exp

public lemma log (p : Number x) (v : 0 ≤ x) : Number (Real.log x) := by
  unfold Number at *
  rw [Complex.ofReal_log v]
  exact p.log

public lemma half : Number (1/2) := one.div two
public lemma quarter : Number (1/4) := one.div four

end Number

@[expose] public def Elementary (φ : ℝ → ℝ) :=
  ∃ f, Formula f ∧ ∀ x : ℝ, φ x = (f x).im

end
end MandelbrotArea.AnalyticSum
