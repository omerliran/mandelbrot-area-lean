module

public import MandelbrotArea.CenterJacobian
public import MandelbrotArea.CriticalPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No neutral roots in the critical polynomial at a periodic center

The monic reversal has integral coefficients in the ring of algebraic
integers. At a root its top power is divisible by two. On the unit circle
the inverse is also integral by complex conjugation, which is impossible.
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open Polynomial
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.CenterMotion
noncomputable section


variable {a b z w : ℂ} {n i j k : ℕ} {r R : ℝ}

open Transverse

private lemma two_int : IsIntegral ℤ (2:ℂ) := by
  rw [← one_add_one_eq_two]
  exact isIntegral_one.add isIntegral_one

private lemma monic_test (ha : IsIntegral ℤ a) (i : ℕ) :
    ∃ p : (integralClosure ℤ ℂ)[X], p.Monic ∧ p.natDegree = i ∧
      ∀ z : ℂ, aeval z p = Transverse.B a z i := by
  induction i with
  | zero => exact ⟨1,monic_one,natDegree_one,fun z ↦ by simp [Transverse.B]⟩
  | succ i ih =>
    obtain ⟨p,hp,d,e⟩ := ih
    let u : integralClosure ℤ ℂ := ⟨2 * critical i a,two_int.mul (integral_values ha i).1⟩
    have l : (C u * p).natDegree < ((X : (integralClosure ℤ ℂ)[X]) ^ (i+1)).natDegree := by
      rw [natDegree_X_pow]
      exact (natDegree_C_mul_le u p).trans_lt (by omega)
    refine ⟨C u * p + X ^ (i+1), (monic_X_pow _).add_of_right (degree_lt_degree l),
      ?_,fun z ↦ ?_⟩
    · rw [natDegree_add_eq_right_of_natDegree_lt l,natDegree_X_pow]
    · rw [map_add,map_mul,aeval_C,e,map_pow,aeval_X,Transverse.B]
      rfl

public lemma integral_root (ha : IsIntegral ℤ a) (e : Transverse.B a z n = 0) : IsIntegral ℤ z := by
  obtain ⟨p,hp,_,v⟩ := monic_test ha n
  exact isIntegral_trans (A := integralClosure ℤ ℂ) z ⟨p,hp,(v z).trans e⟩

private lemma test_int (ha : IsIntegral ℤ a) (hz : IsIntegral ℤ z) (i : ℕ) :
    IsIntegral ℤ (Transverse.B a z i) := by
  induction i with
  | zero => exact isIntegral_one
  | succ i ih => exact ((two_int.mul (integral_values ha i).1).mul ih).add (hz.pow _)

private lemma indivisible {u : ℂ} (hu : IsIntegral ℤ u) (e : 2 * u + 1 = 0) : False := by
  have v : ((-1/2:ℚ) : ℂ) = u := by push_cast; linear_combination -e/2
  have h : IsIntegral ℤ ((-1/2:ℚ) : ℂ) := v.symm ▸ hu
  obtain ⟨d,hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp h)
  have l : (2:ℚ)*d = -1 := by
    rw [show (d:ℚ) = -1/2 by simpa using hd]
    norm_num
  have : 2*d = -1 := by exact_mod_cast l
  omega

public theorem no_neutral (ha : IsIntegral ℤ a) (hz : ‖z‖ = 1) (n : ℕ) : Transverse.B a z n ≠ 0 := by
  cases n with
  | zero => simp [Transverse.B]
  | succ n =>
    intro e
    have zint := integral_root ha e
    have ci : IsIntegral ℤ (conj z) := zint.map (starRingEnd ℂ).toIntAlgHom
    have one : z^(n+1)*(conj z)^(n+1) = 1 := by
      rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
      simp
    apply indivisible (((integral_values ha n).1.mul (test_int ha zint n)).mul (ci.pow (n+1)))
    rw [Transverse.B] at e
    linear_combination (conj z)^(n+1)*e - one

public theorem vector_ne (ha : critical n a = 0) (hz : ‖z‖ = 1) : vector a z n ≠ 0 := by
  have h : ‖z⁻¹‖ = 1 := by rw [norm_inv,hz,inv_one]
  have m := no_neutral (center_integral ha) h n
  have t : z⁻¹ ≠ 0 := norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)
  rw [Transverse.reverse t,inv_inv] at m
  exact right_ne_zero_of_mul m

end
end MandelbrotArea.Periods.Renorm.CenterMotion
