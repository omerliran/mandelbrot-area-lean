module

public import MandelbrotArea.LatticeCode
public import MandelbrotArea.ThetaSeries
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
# A single real elementary function for a special value of a polynomial theta series
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

namespace Extension
variable {β : Type} {T : β → ℝ → ℝ}

@[expose] public def listSum (l : List β) (p : ∀ i, Extension (T i)) :
    Extension (fun x ↦ (l.map fun i ↦ T i x).sum) := by
  induction l with
  | nil => exact constant 0 .zero
  | cons i l h => simp only [List.map_cons,List.sum_cons]; exact (p i).add h

@[expose] public def listProd (l : List β) (p : ∀ i, Extension (T i)) :
    Extension (fun x ↦ (l.map fun i ↦ T i x).prod) := by
  induction l with
  | nil => exact constant 1 .one
  | cons i l h => simp only [List.map_cons,List.prod_cons]; exact (p i).mul h

@[expose] public def sum (s : Finset β) (p : ∀ i, Extension (T i)) :
    Extension (fun x ↦ ∑ i ∈ s, T i x) := by
  simp_rw [← Finset.sum_map_toList]
  exact listSum _ p

@[expose] public def prod (s : Finset β) (p : ∀ i, Extension (T i)) :
    Extension (fun x ↦ ∏ i ∈ s, T i x) := by
  simp_rw [← Finset.prod_map_toList]
  exact listProd _ p

end Extension

open MvPolynomial PolynomialGrid LatticeTheta

variable (c : Code D) (P : MvPolynomial (Fin D) ℤ)

@[expose] public def evaluate (t : ℝ) :=
  ∑ d ∈ P.support, (P.coeff d:ℝ) * ∏ i ∈ d.support, (c.val t i) ^ d i

public lemma evaluate_key (x : Fin D → ℕ) : evaluate c P (c.key x) = (evalZ P x:ℝ) := by
  rw [evaluate,evalZ,eval_eq]
  push_cast
  simp only [c.agree]

@[expose] public def powerLog (t : ℝ) := evaluate c P t * (-Real.log 4)

@[expose] public def formula : Extension (powerLog c P) :=
  (Extension.sum P.support (fun d ↦ (Extension.constant (P.coeff d:ℝ) (.int _)).mul
    (Extension.prod d.support (fun i ↦ (c.extend Extension.identity i).pow (d i))))).mul
    (Extension.constant _ (Number.four.log (by norm_num)).neg)

public lemma weight_key (x : Fin D → ℕ) (h : 0 < evalZ P x) :
    ↑(Real.exp (powerLog c P (c.key x))) = LatticeTheta.term P (1/4) x := by
  have q : ↑(evalZ P x).toNat = (evalZ P x:ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
  rw [powerLog,evaluate_key, ← q, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  simp [LatticeTheta.term]

public theorem samples (p : ∀ x, 0 < evalZ P x) (h : HasSum (LatticeTheta.term P (1/4)) (a:ℂ)) :
    HasSum (fun n : ℕ ↦ Real.exp (powerLog c P n)) a := by
  apply c.key.hasSum_iff.mp
  apply Complex.hasSum_ofReal.mp
  exact h.congr_fun fun x ↦ weight_key c P x (p x)

end
end MandelbrotArea.AnalyticSum
