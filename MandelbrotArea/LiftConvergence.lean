module

public import MandelbrotArea.LiftCoefficients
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
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.TaylorSeries

/-!
Convergence of bounded lifts on the full open disk.
Cauchy estimates on an intermediate circle give a summable
majorant independent of the number of lifts.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

namespace Lifts

variable {a z : ℂ} {n i : ℕ} {r s : ℝ} {F : ℕ → ℕ → ℂ → ℂ} (h : Lifts a n r F)
include h

public lemma majorize (u : i ≤ n) (p : 0 < s) (b : s < r) (z : ℂ) (j k : ℕ) :
    ‖coeff (F j i) k * z^k‖ ≤ 8 * (‖z‖/s)^k := by
  have m := closedBall_subset_ball (x := (0:ℂ)) b
  have q := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k p
    ((h.ana j i u).differentiableOn.diffContOnCl_ball m)
    (fun t ht ↦ h.bound j i u t (m (sphere_subset_closedBall ht)))
  rw [norm_mul,norm_pow,coeff,norm_div,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right q (Nat.cast_nonneg k.factorial)) (by positivity)).trans_eq ?_
  rw [div_pow]
  have y : 0 < (k.factorial:ℝ) := by positivity
  field_simp

public theorem converges (u : i ≤ n) (b : z ∈ ball (0:ℂ) r) :
    Tendsto (fun j ↦ F j i z) atTop (𝓝 (critical i a)) := by
  have p := mem_ball_zero_iff.mp b
  obtain ⟨s,t,v⟩ := exists_between p
  have y := (norm_nonneg _).trans_lt t
  have m := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) y.le)
    ((div_lt_one y).mpr t)).mul_left 8
  let L := fun k : ℕ ↦ if k = 0 then critical i a else (0:ℂ)
  have d (k : ℕ) : Tendsto (fun j ↦ coeff (F j i) k * z^k) atTop (𝓝 (L k)) := by
    by_cases e : k = 0
    · simp [e,L,Reversion.zero,h.base _ _ u]
    · simpa only [L,ite_eq_right e,zero_mul] using! (h.decay u (Nat.pos_of_ne_zero e)).mul_const (z^k)
  have l := tendsto_tsum_of_dominated_convergence
    (f := fun j k ↦ coeff (F j i) k * z^k) m d (Eventually.of_forall (h.majorize u y v z))
  have w : ∑' k, L k = critical i a := by simp [L]
  rw [w] at l
  refine l.congr' (Eventually.of_forall fun j ↦ HasSum.tsum_eq ?_)
  refine (Complex.hasSum_taylorSeries_on_ball (h.ana j i u).differentiableOn b).congr_fun
    (fun k ↦ ?_)
  simp only [coeff,smul_eq_mul,sub_zero,div_eq_mul_inv]
  ring

public theorem rigid {b : ℂ} (p : z ∈ ball (0:ℂ) r) (v : ∀ j, F j 0 z = b) :
    a = b := by
  have t := h.converges (Nat.zero_le _) p
  simp_rw [v] at t
  exact tendsto_nhds_unique t tendsto_const_nhds

end Lifts

end
end MandelbrotArea.Rigidity
