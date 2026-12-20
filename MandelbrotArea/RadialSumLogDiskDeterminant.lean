module

public import MandelbrotArea.RadialSumLogDiskRoots
public import MandelbrotArea.PowerRegular
public import MandelbrotArea.PowerLocal
public import MandelbrotArea.Divisors
public import MandelbrotArea.MultiplierProjection
public import MandelbrotArea.MultiplierArea
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The multiplier resultant with all algebraic multiplicities
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
open Polynomial

public lemma map_iterate {R : Type*} [CommRing R] (φ : R →+* ℂ) (a : R) (n : ℕ) :
    (iteratePoly a n).map φ = iteratePoly (φ a) n ∧
    (multiplierPoly a n).map φ = multiplierPoly (φ a) n := by
  induction n with
  | zero => simp [iteratePoly,multiplierPoly]
  | succ n ih => simp [iteratePoly,multiplierPoly,ih.1,ih.2]

public lemma eval_multiplier (c z : ℂ) (n : ℕ) :
    (multiplierPoly c n).eval z = mulAt c z n := by
  induction n with
  | zero => simp [multiplierPoly,mulAt,orbit]
  | succ n ih =>
    rw [multiplierPoly,eval_mul,eval_mul,Susceptibility.iterate_eval,ih]
    simp [mulAt,orbit,(state c z n).1]

public lemma inner_product {R : Type*} [CommRing R] [IsDomain R]
    (φ : R →+* ℂ) (a t : R) (h : 0 < n) :
    φ (innerRes a 1 t n) =
      ((periodPoly (φ a) n).roots.map (fun z ↦ φ t - mulAt (φ a) z n)).prod := by
  let u := C t - C (1:R)*multiplierPoly a n
  let f := periodPoly a n
  have A := monic_period a h
  have d := resultant_eq_prod_eval (f.map φ) (u.map φ) u.natDegree natDegree_map_le
    (IsAlgClosed.splits _)
  have b : f.Monic := A
  rw [b.natDegree_map,resultant_map_map,(b.map φ).leadingCoeff,one_pow,one_mul] at d
  refine d.trans ?_
  have v : f.map φ = periodPoly (φ a) n := by
    simp [f,periodPoly,(map_iterate φ a n).1]
  simp [v,u,(map_iterate φ a n).2,eval_multiplier]

/-- Evaluation at a pair of complex numbers of the universal
multiplier resultant. All fixed points retain their multiplicities. -/
public theorem equation_product (h : 0 < n) (w c : ℂ) :
    equation n w c =
      ((periodPoly c n).roots.map (fun z ↦ w - mulAt c z n)).prod := by
  have a := inner_product (MvPolynomial.eval (fun i : Bool ↦ if i then w else c))
    (MvPolynomial.X false) (MvPolynomial.X true) h
  simp only [MvPolynomial.eval_X,Bool.false_eq_true,ite_false,ite_true] at a
  exact a

end
end MandelbrotArea.Periods.RadialSum.LogDisk
