module

public import MandelbrotArea.DiagonalPair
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
# Analytic coordinate functions on a finite-dimensional lattice
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public structure Code (n : ℕ) where
  key : (Fin n → ℕ) ≃ ℕ
  val : ℝ → Fin n → ℝ
  agree : ∀ (x : Fin n → ℕ) (i : Fin n), val (key x) i = x i
  extend : ∀ {F : ℝ → ℝ}, Extension F → (i : Fin n) → Extension (fun t ↦ val (F t) i)

namespace Code

@[expose] public def first : Code 1 where
  key := Equiv.funUnique _ _
  val t _ := t
  agree x i := by simp [Equiv.funUnique_apply,Subsingleton.elim i default]
  extend := fun e _ ↦ e

@[expose] public def next (c : Code n) : Code (n+1) where
  key := (Fin.consEquiv (fun _ ↦ ℕ)).symm.trans
    (((Equiv.refl _).prodCongr c.key).trans cantor)
  val t := Fin.cons (fstN t) (c.val (sndN t))
  agree x i := by
    change Fin.cons (α:=fun _ : Fin (n+1) ↦ ℝ) (fstN (pair (x 0,c.key (Fin.tail x))))
      (c.val (sndN (pair (x 0,c.key (Fin.tail x))))) i = (x i:ℝ)
    rw [fst_pair,snd_pair]
    cases i using Fin.cases
    · simp
    simp [c.agree,Fin.tail_def]
  extend := by
    intro F d i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact d.fstN
    | succ i => simp only [Fin.cons_succ]; exact c.extend d.sndN i

@[expose] public def ofPos (h : 0 < n) : Code n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact first
    | succ m => exact (ih (by omega)).next

end Code

end
end MandelbrotArea.AnalyticSum
