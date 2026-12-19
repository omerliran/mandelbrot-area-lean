module

public import MandelbrotArea.SurgeryFlightPressureRoot
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Ray.Koebe.Koebe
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
# The even part of a finite Taylor polynomial in the squared coordinate
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}

@[expose] public def full (b : Fin (N+1) → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.C (b i)*Polynomial.X^(i:ℕ)

public lemma full_eval (b : Fin (N+1) → ℂ) (z : ℂ) : (full b).eval z = poly b z := by
  simp only [full,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,poly]

public lemma full_ne (b : b₀ ≠ 0) : full b₀ ≠ 0 := by
  intro e
  apply b
  ext i
  have j := congrArg (fun p : Polynomial ℂ ↦ p.coeff (i:ℕ)) e
  simp only [full,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero,Fin.val_inj] at j
  simpa using j

@[expose] public def double (b : Fin (N+1) → ℂ) : Polynomial ℂ :=
  ∑ i, Polynomial.C (b i+(-1:ℂ)^(i:ℕ)*b i)*Polynomial.X^((i:ℕ)/2)

public lemma degree (b : Fin (N+1) → ℂ) : (double b).natDegree ≤ N/2 := by
  unfold double
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [Polynomial.natDegree_X_pow]
  exact Nat.div_le_div_right (Nat.le_of_lt_succ i.isLt)

public lemma term (v z : ℂ) (n : ℕ) :
    v*z^n+v*(-z)^n = (v+(-1:ℂ)^n*v)*(z^2)^(n/2) := by
  rcases Nat.even_or_odd n with e|e
  · rw [e.neg_pow,e.neg_pow,one_pow,← pow_mul]
    have w : 2*(n/2) = n := by obtain ⟨m,q⟩ := e; omega
    rw [w]
    ring
  rw [e.neg_pow,e.neg_pow,one_pow]
  ring

public lemma even_eval (b : Fin (N+1) → ℂ) (z : ℂ) :
    poly b z + poly b (-z) = (double b).eval (z^2) := by
  simp only [poly,← Finset.sum_add_distrib,double,Polynomial.eval_finsetSum,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  exact Finset.sum_congr rfl (fun _ _ ↦ term _ _ _)

public lemma even_analytic (b : Fin (N+1) → ℂ) :
    AnalyticOnNhd ℂ (fun z ↦ (double b).eval z) univ := by
  simp only [double,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X]
  intro x _
  exact Finset.analyticAt_fun_sum _ (fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _))

public lemma full_analytic (b : Fin (N+1) → ℂ) : AnalyticOnNhd ℂ (poly b) univ := by
  intro x _
  unfold poly
  exact Finset.analyticAt_fun_sum _ (fun _ _ ↦ analyticAt_const.mul (analyticAt_id.pow _))

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
