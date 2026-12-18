module

public import MandelbrotArea.PrecriticalCoverage
public import MandelbrotArea.PositiveCrossing
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
Strict spectral contraction for the critical-orbit lift

The geometric nonexpansion argument leaves the unit circle.
The reversed characteristic polynomial is monic over the
algebraic integers. A unit-modulus eigenvalue would be the
conjugate of an algebraic integer, contradicting the constant
term modulo two.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Polynomial

variable {a z μ : ℂ} {n : ℕ}

private lemma monic (h : IsIntegral ℤ a) (n : ℕ) :
    ∃ P : (integralClosure ℤ ℂ)[X], P.Monic ∧ P.natDegree = n ∧
      ∀ z : ℂ, aeval z P = B a z n := by
  induction n with
  | zero => exact ⟨1,monic_one,natDegree_one,fun z ↦ by simp [Renorm.Transverse.B]⟩
  | succ n ih =>
    obtain ⟨P,_,t,v⟩ := ih
    let b : integralClosure ℤ ℂ := ⟨critical n a,(integral_values h n).1⟩
    have u : (C (2*b) * P).natDegree < ((X : (integralClosure ℤ ℂ)[X])^(n+1)).natDegree := by
      rw [natDegree_X_pow]
      exact (natDegree_C_mul_le _ _).trans_lt (by omega)
    refine ⟨C (2*b)*P + X^(n+1), (monic_X_pow _).add_of_right (degree_lt_degree u),
      (natDegree_add_eq_right_of_natDegree_lt u).trans (natDegree_X_pow _),fun z ↦ ?_⟩
    rw [map_add,map_mul,aeval_C,map_mul,map_ofNat,map_pow,aeval_X,v]
    rfl

public lemma integral_root (p : critical n a = 0) (u : B a z n = 0) :
    IsIntegral ℤ z := by
  obtain ⟨P,b,_,e⟩ := monic (center_integral p) n
  exact isIntegral_trans (A := integralClosure ℤ ℂ) z ⟨P,b,(e z).trans u⟩

private lemma integral_vector (h : IsIntegral ℤ a) (k : IsIntegral ℤ μ) (n : ℕ) :
    IsIntegral ℤ (vector a μ n) := by
  induction n with
  | zero => exact isIntegral_one
  | succ n ih =>
    have two : IsIntegral ℤ (2:ℂ) := by rw [← one_add_one_eq_two]; exact isIntegral_one.add isIntegral_one
    exact (((two.mul (integral_values h n).1).mul k).mul ih).add isIntegral_one

public lemma no_unit (p : critical n a = 0) (e : vector a μ n = 0)
    (m : ‖μ‖ = 1) : False := by
  have u : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [m]; norm_num)
  have w : B a μ⁻¹ n = 0 := by rw [reverse (inv_ne_zero u),inv_inv,e,mul_zero]
  have k : IsIntegral ℤ (starRingEnd ℂ (μ⁻¹)) :=
    (integral_root p w).map_of_comp_eq (RingHom.id ℤ) (starRingEnd ℂ)
      (by ext; simp)
  rw [Complex.inv_eq_conj m,starRingEnd_apply,starRingEnd_apply,star_star] at k
  cases n with
  | zero => simp [vector] at e
  | succ n =>
    have s := center_integral p
    exact no_halves _ ((((integral_values s n).1.mul k).mul (integral_vector s k n)).neg)
      (by rw [vector] at e; linear_combination -e)

public theorem spectrum (p : critical n a = 0) (h : ∀ i < n, critical i a ≠ 0)
    (e : vector a μ n = 0) : ‖μ‖ < 1 := by
  rcases lt_trichotomy ‖μ‖ 1 with l|l|l
  · exact l
  · exact (no_unit p e l).elim
  · exact ((Post.of_center p h).no_expansion l (by simp [e])).elim

end
end MandelbrotArea.Rigidity
