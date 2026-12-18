module

public import MandelbrotArea.StableLift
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
Repeated holomorphic lifts flatten coefficient by coefficient.
The quotient shift eliminates the nonlinear terms formed from
coefficients of smaller positive orders.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

public structure Lifts (a : ℂ) (n : ℕ) (r : ℝ) (F : ℕ → ℕ → ℂ → ℂ) : Prop where
  pos : 0 < r
  closed : critical n a = 0
  first : ∀ i < n, critical i a ≠ 0
  base : ∀ j i, i ≤ n → F j i 0 = critical i a
  endpt : ∀ j, ∀ t ∈ ball (0:ℂ) r, F j n t = 0
  ana : ∀ j i, i ≤ n → AnalyticOnNhd ℂ (F j i) (ball 0 r)
  bound : ∀ j i, i ≤ n → ∀ t ∈ ball (0:ℂ) r, ‖F j i t‖ ≤ 8
  step : ∀ j i, i < n → ∀ t ∈ ball (0:ℂ) r, F j (i+1) t = (F (j+1) i t)^2 + F j 0 t

namespace Lifts
variable {a : ℂ} {n i k : ℕ} {r : ℝ} {F : ℕ → ℕ → ℂ → ℂ} (h : Lifts a n r F)
include h

lemma expand (u : i < n) (j k : ℕ) :
    coeff (F j (i+1)) (k+1) =
      (2*critical i a*coeff (F (j+1) i) (k+1) + coeff (F j 0) (k+1)) +
      ∑ d ∈ Finset.range k, coeff (F (j+1) i) (d+1) * coeff (F (j+1) i) (k-d) := by
  have g : F j (i+1) =ᶠ[𝓝 0] fun t ↦ F (j+1) i t * F (j+1) i t + F j 0 t := by
    filter_upwards [ball_mem_nhds _ h.pos] with t ht
    rw [h.step _ _ u _ ht,sq]
  have b := h.ana (j+1) i u.le _ (mem_ball_self h.pos)
  rw [coeff_congr g,coeff_add (b.fun_mul b) (h.ana j 0 (Nat.zero_le _) _ (mem_ball_self h.pos)),
    coeff_mul b b,Finset.sum_range_succ,Finset.sum_range_succ' _ k]
  simp only [Nat.add_sub_add_right,Nat.sub_self, Nat.sub_zero,Reversion.zero,h.base _ _ u.le]
  ring

public theorem decay (u : i ≤ n) (p : 0 < k) :
    Tendsto (fun j ↦ coeff (F j i) k) atTop (𝓝 0) := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let v := fun i j ↦ coeff (F j i) (k+1)
  let y : ℕ → Classes := fun i ↦ Submodule.Quotient.mk (v i)
  have z : y n = 0 := by
    have e : v n = 0 := by
      funext j
      have g : F j n =ᶠ[𝓝 0] fun _ ↦ 0 := by
        filter_upwards [ball_mem_nhds (0:ℂ) h.pos] with t ht using h.endpt j t ht
      simp [v,coeff,g.iteratedDeriv_eq]
    simp [y,e]
  have b : Recurs a n y := by
    intro i hi
    let X := fun d j ↦ coeff (F (j+1) i) (d+1) * coeff (F (j+1) i) (k-d)
    have q (d : ℕ) (hd : d ∈ Finset.range k) : Tendsto (X d) atTop (𝓝 0) := by
      have l := Finset.mem_range.mp hd
      have e := ((ih (d+1) (by omega) hi.le (by omega)).mul
        (ih (k-d) (by omega) hi.le (by omega))).comp (tendsto_add_atTop_nat 1)
      simpa only [mul_zero] using! e
    have t := tendsto_finsetSum (a := fun _ ↦ (0:ℂ)) _ q
    rw [Finset.sum_const_zero] at t
    change Submodule.Quotient.mk (v (i+1)) = (2*critical i a) •
      (Submodule.Quotient.mk (fun j ↦ v i (j+1)) : Classes) + Submodule.Quotient.mk (v 0)
    rw [← Submodule.Quotient.mk_smul,← Submodule.Quotient.mk_add,← sub_eq_zero,
      ← Submodule.Quotient.mk_sub,Submodule.Quotient.mk_eq_zero]
    refine t.congr' (Eventually.of_forall fun j ↦ ?_)
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,X,h.expand hi,
      add_sub_cancel_left]
  exact (Submodule.Quotient.mk_eq_zero vanishing).mp (all_zero h.closed h.first b z u)

end Lifts

end
end MandelbrotArea.Rigidity
